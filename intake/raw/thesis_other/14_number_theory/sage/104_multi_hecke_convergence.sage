"""
104_multi_hecke_convergence.sage
Test the Serre convergence at ALL Hecke frequencies q = 2, 3, 5, 7
simultaneously. Each T_q has its own KM measure at degree q+1.

The argument needs convergence at every q because zeta's Euler product
runs over all primes. The q=1 limit (the archimedean place) is where
the gap closes.

OUTPUT: data only.
"""

from sage.all import *
import numpy as np
from scipy import integrate

def km_density_q(x, q_val):
    sq = 4*q_val - x**2
    if sq <= 0:
        return 0.0
    denom = (q_val + 1)**2 - x**2
    if abs(denom) < 1e-12:
        return 0.0
    return (q_val + 1) * np.sqrt(sq) / (2 * np.pi * denom)

def Phi_KM_q(theta, q_val):
    sqrt_q = np.sqrt(q_val)
    bound = 2*sqrt_q - 1e-8
    def integrand(x):
        val = 2*np.cos(theta) - x/sqrt_q
        if abs(val) < 1e-15:
            return 0.0
        return np.log(abs(val)) * km_density_q(x, q_val)
    result, _ = integrate.quad(integrand, -bound, bound, limit=200)
    return result

print("=" * 72)
print(" MULTI-HECKE CONVERGENCE: T_q AT q = 2, 3, 5, 7")
print("=" * 72)

theta_test = np.pi / 4
hecke_qs = [2, 3, 5, 7]

# Precompute KM targets
km_targets = {}
for q_val in hecke_qs:
    km_targets[q_val] = Phi_KM_q(theta_test, q_val)
    print(f"  Phi_KM(pi/4, q={q_val}) = {km_targets[q_val]:.8f}")

print(f"\n  {'p':>5s} {'H':>4s}", end="")
for q_val in hecke_qs:
    print(f" {'err_q='+str(q_val):>10s}", end="")
print(f" {'max_err':>10s}")
print("  " + "-" * (10 + 10*len(hecke_qs) + 12))

test_primes = [p for p in primes(11, 800)]
results = []

for p in test_primes:
    try:
        BM = BrandtModule(p)
        n = BM.dimension()
        if n < 3:
            continue

        errors = []
        for q_val in hecke_qs:
            B_q = BM.hecke_matrix(q_val)
            B_mat = matrix(ZZ, n, n, lambda i,j: B_q[i,j])
            evs = sorted(B_mat.change_ring(RDF).eigenvalues(), reverse=True)
            cusp = [float(e) for e in evs[1:]]
            sqrt_q = np.sqrt(q_val)

            vals = [np.log(abs(2*np.cos(theta_test) - lam/sqrt_q))
                    for lam in cusp
                    if abs(2*np.cos(theta_test) - lam/sqrt_q) > 1e-15]
            if vals:
                phi_p = np.mean(vals)
            else:
                phi_p = 0
            err = abs(phi_p - km_targets[q_val])
            errors.append(err)

        max_err = max(errors)
        results.append((int(p), n, errors, max_err))

        if p in [23, 67, 107, 167, 197, 263, 349, 431, 599, 797] or len(results) % 30 == 0:
            marker = "*" if p in [23, 67, 107, 167, 197, 263, 349] else " "
            line = f"  {int(p):>4d}{marker} {n:>4d}"
            for err in errors:
                line += f" {err:>10.4f}"
            line += f" {max_err:>10.4f}"
            print(line)

    except Exception:
        pass

# Summary
print(f"\n  CONVERGENCE RATE BY H (max error over all q)")
print(f"  {'H range':>12s}", end="")
for q_val in hecke_qs:
    print(f" {'mean_q='+str(q_val):>10s}", end="")
print(f" {'mean_max':>10s} {'count':>6s}")
print("  " + "-" * (12 + 10*len(hecke_qs) + 18))

for h_lo, h_hi in [(2,10), (10,20), (20,30), (30,50), (50,70)]:
    bin_data = [(errs, mx) for p, h, errs, mx in results if h_lo <= h < h_hi]
    if bin_data:
        means = [np.mean([errs[i] for errs, _ in bin_data]) for i in range(len(hecke_qs))]
        mean_max = np.mean([mx for _, mx in bin_data])
        line = f"  {f'{h_lo}-{h_hi}':>12s}"
        for m in means:
            line += f" {m:>10.4f}"
        line += f" {mean_max:>10.4f} {len(bin_data):>6d}"
        print(line)

# The q → 1 question
print(f"\n\n  THE q → 1 LIMIT")
print(f"  " + "-" * 40)
print(f"  At q = 1: the gap (sqrt(q)-1)^2 = 0")
print(f"  The KM measure at q = 1 degenerates:")
print(f"  support [-2, 2], density → (2/pi)*sqrt(4-x^2)/(4-x^2) = 1/(pi*sqrt(4-x^2))")
print(f"  which is the ARCSINE distribution — the semicircle's INVERSE")
print(f"  (heavy tails at ±2 instead of the semicircle's peak at 0)")

# Actually compute the q=1 KM density
print(f"\n  KM density at q = 1, 2, 3, 5 evaluated at x = 0 and x = 1.5:")
for q_val in [1.01, 1.5, 2, 3, 5]:
    d0 = km_density_q(0, q_val)
    d15 = km_density_q(1.5, q_val)
    print(f"    q = {q_val:>5.2f}: mu(0) = {d0:.6f}, mu(1.5) = {d15:.6f}")
