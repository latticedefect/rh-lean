"""
103_full_tower_convergence.sage
Test Phi_p(theta) convergence to Phi_KM(theta) over ALL primes.

The argument is not about level 167 specifically — it's about the
Serre limit p → ∞. Test at 100+ primes and measure the convergence
rate. The convergence must hold at EVERY theta, not just pi/4.

OUTPUT: data only.
"""

from sage.all import *
import numpy as np
from scipy import integrate

q = 2
sqrt_q = np.sqrt(q)

def km_density(x):
    sq = 4*q - x**2
    if sq <= 0:
        return 0
    denom = (q + 1)**2 - x**2
    if abs(denom) < 1e-12:
        return 0
    return (q + 1) * np.sqrt(sq) / (2 * np.pi * denom)

def Phi_KM(theta):
    bound = 2*sqrt_q - 1e-8
    def integrand(x):
        val = 2*np.cos(theta) - x/sqrt_q
        if abs(val) < 1e-15:
            return 0
        return np.log(abs(val)) * km_density(x)
    result, _ = integrate.quad(integrand, -bound, bound, limit=200)
    return result

# Precompute Phi_KM at test thetas
test_thetas = [np.pi/6, np.pi/4, np.pi/3, np.pi/2, 2*np.pi/3]
phi_km_vals = {t: Phi_KM(t) for t in test_thetas}

print("=" * 72)
print(" FULL TOWER CONVERGENCE: Phi_p → Phi_KM AT ALL PRIMES")
print("=" * 72)

print(f"\n  KM targets:")
for t in test_thetas:
    label = {np.pi/6: "pi/6", np.pi/4: "pi/4", np.pi/3: "pi/3",
             np.pi/2: "pi/2", 2*np.pi/3: "2pi/3"}[t]
    print(f"    Phi_KM({label}) = {phi_km_vals[t]:.8f}")

print(f"\n  {'p':>5s} {'H':>4s}", end="")
for t in test_thetas:
    print(f" {'|err|':>10s}", end="")
print(f" {'max|err|':>10s} {'converged?':>12s}")
print("  " + "-" * (10 + 10*len(test_thetas) + 24))

all_primes = [p for p in primes(11, 1500)]
converged_count = 0
total_tested = 0

for p in all_primes:
    try:
        BM = BrandtModule(p)
        B = BM.hecke_matrix(2)
        n = B.nrows()
        if n < 3:
            continue
        B_mat = matrix(ZZ, n, n, lambda i,j: B[i,j])
        evs = sorted(B_mat.change_ring(RDF).eigenvalues(), reverse=True)
        cusp = [float(e) for e in evs[1:]]

        errors = []
        for t in test_thetas:
            phi_p = np.mean([np.log(abs(2*np.cos(t) - lam/sqrt_q))
                            for lam in cusp
                            if abs(2*np.cos(t) - lam/sqrt_q) > 1e-15])
            err = abs(phi_p - phi_km_vals[t])
            errors.append(err)

        max_err = max(errors)
        total_tested += 1
        conv = max_err < 0.1
        if conv:
            converged_count += 1

        # Print selected primes
        if p in [23, 67, 107, 167, 197, 263, 349] or n in [50, 100] or \
           p == all_primes[-1] or total_tested % 25 == 0:
            marker = "*" if p in [23, 67, 107, 167, 197, 263, 349] else " "
            line = f"  {int(p):>4d}{marker} {n:>4d}"
            for err in errors:
                line += f" {err:>10.4f}"
            line += f" {max_err:>10.4f} {'YES' if conv else 'no':>12s}"
            print(line)

    except Exception:
        pass

print(f"\n  Converged (max|err| < 0.1): {converged_count}/{total_tested}"
      f" = {100*converged_count/total_tested:.1f}%")

# The convergence rate
print(f"\n  CONVERGENCE RATE: max|err| vs H")
print(f"  {'H range':>12s} {'mean max|err|':>14s} {'count':>6s}")
print("  " + "-" * 36)

# Recompute with H tracking
h_errors = []
for p in all_primes:
    try:
        BM = BrandtModule(p)
        B = BM.hecke_matrix(2)
        n = B.nrows()
        if n < 3:
            continue
        B_mat = matrix(ZZ, n, n, lambda i,j: B[i,j])
        evs = sorted(B_mat.change_ring(RDF).eigenvalues(), reverse=True)
        cusp = [float(e) for e in evs[1:]]

        max_err = 0
        for t in test_thetas:
            phi_p = np.mean([np.log(abs(2*np.cos(t) - lam/sqrt_q))
                            for lam in cusp
                            if abs(2*np.cos(t) - lam/sqrt_q) > 1e-15])
            err = abs(phi_p - phi_km_vals[t])
            max_err = max(max_err, err)

        h_errors.append((n, max_err))
    except:
        pass

# Bin by H
for h_lo, h_hi in [(2,10), (10,20), (20,40), (40,60), (60,80), (80,120)]:
    bin_errs = [e for h, e in h_errors if h_lo <= h < h_hi]
    if bin_errs:
        print(f"  {f'{h_lo}-{h_hi}':>12s} {np.mean(bin_errs):>14.6f} {len(bin_errs):>6d}")
