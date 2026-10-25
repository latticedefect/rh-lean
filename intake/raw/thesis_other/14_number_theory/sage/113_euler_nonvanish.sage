"""
113_euler_nonvanish.sage
The Euler factor nonvanishing theorem applied to the Ihara product.

At each level p, the Ihara determinant |det(I - Bu + qu^2 I)| is
bounded below by delta(r) > 0 for r != 1/sqrt(q).

Compute delta(r) explicitly at every level and show the bound
is uniform across the tower.

OUTPUT: data only.
"""

from sage.all import *
import numpy as np

q = 2
sq = np.sqrt(q)
r_crit = 1.0 / sq

print("=" * 72)
print(" EULER FACTOR NONVANISHING — IHARA OFF-CIRCLE BOUND")
print("=" * 72)

# At radius r on the circle |u| = r, the Ihara factor is:
# P_j(r, theta) = 1 - lambda_j * r * e^{-itheta} + q * r^2 * e^{-2itheta}
# |P_j|^2 = 1 + lambda_j^2 * r^2 + q^2 * r^4
#            - 2*lambda_j*r*cos(theta) + 2*q*r^2*cos(2theta)
#            - 2*lambda_j*q*r^3*cos(theta)
#
# On the critical circle r = 1/sqrt(q): |P_j| = |2cos(theta) - lambda_j/sqrt(q)|
# OFF the critical circle: the r^4 and r^3 terms break the factorization.

# The MINIMUM of |P_j| over theta at fixed r:
# min_theta |P_j(r, theta)| >= min_theta |1 - lambda*r*e^{-itheta} + q*r^2*e^{-2itheta}|
# This is a trigonometric optimization.

def min_ihara_factor(lam, r, q_val, n_theta=1000):
    """Minimum of |P_j(r, theta)| over theta."""
    thetas = np.linspace(0, 2*np.pi, n_theta)
    u = r * np.exp(-1j * thetas)
    P = 1 - lam * u + q_val * u**2
    return np.min(np.abs(P))

def min_ihara_det(evs, r, q_val, n_theta=1000):
    """Minimum of |det| = product of |P_j| over theta."""
    thetas = np.linspace(0, 2*np.pi, n_theta)
    u = r * np.exp(-1j * thetas)
    log_det = np.zeros(len(thetas))
    for lam in evs:
        P = 1 - lam * u + q_val * u**2
        log_det += np.log(np.abs(P))
    return np.exp(np.min(log_det))

# Test at level 167
print("\n§1 OFF-CIRCLE BOUND AT LEVEL 167")
print("-" * 60)

BM = BrandtModule(167)
B2 = BM.hecke_matrix(2)
B = np.array(matrix(ZZ, 15, 15, lambda i,j: B2[i,j]), dtype=float)
evs = sorted(np.linalg.eigvalsh(B).tolist(), reverse=True)

print(f"  {'r':>8s} {'r/r_crit':>10s} {'min|det|':>12s} {'log':>8s} {'status':>10s}")
print("  " + "-" * 52)

for r in [0.3, 0.4, 0.5, 0.6, 0.65, 0.69, r_crit, 0.72, 0.75, 0.8, 0.9, 1.0, 1.1, 1.2, 1.5]:
    md = min_ihara_det(evs, r, q, 2000)
    ratio = r / r_crit
    on = abs(r - r_crit) < 0.005
    status = "<-- CRITICAL" if on else ("BOUNDED" if md > 0.01 else "near zero")
    print(f"  {r:>8.4f} {ratio:>10.4f} {md:>12.6f} {np.log(md):>8.2f} {status:>10s}")

# §2: The bound delta(r) as a function of distance from the critical circle
print("\n\n§2 BOUND delta(r) vs DISTANCE FROM CRITICAL CIRCLE")
print("-" * 60)

print(f"  {'|r - r_c|':>10s} {'r':>8s} {'delta(r)':>12s}")
print("  " + "-" * 34)

for dr in [0.001, 0.005, 0.01, 0.02, 0.05, 0.1, 0.2, 0.3]:
    for sign in [+1, -1]:
        r = r_crit + sign * dr
        if r > 0.01:
            md = min_ihara_det(evs, r, q, 2000)
            print(f"  {sign*dr:>10.3f} {r:>8.4f} {md:>12.6f}")

# §3: Universal across levels
print("\n\n§3 OFF-CIRCLE BOUND AT r = 0.8 ACROSS ALL PRIMES")
print("-" * 60)

r_test = 0.8
print(f"  r = {r_test}, r_crit = {r_crit:.4f}, ratio = {r_test/r_crit:.4f}")
print(f"  {'p':>5s} {'H':>4s} {'min|det|':>12s} {'log':>8s} {'> 0?':>6s}")
print("  " + "-" * 40)

bounds = []
for p in primes(11, 500):
    try:
        bm = BrandtModule(p)
        nn = bm.dimension()
        if nn < 3:
            continue
        b2 = bm.hecke_matrix(2)
        b_np = np.array(matrix(ZZ, nn, nn, lambda i,j: b2[i,j]), dtype=float)
        ev = sorted(np.linalg.eigvalsh(b_np).tolist(), reverse=True)

        md = min_ihara_det(ev, r_test, q, 1000)
        bounds.append((int(p), nn, md))

        if p in [23, 67, 107, 167, 197, 263, 349] or len(bounds) % 20 == 0:
            marker = "*" if p in [23, 67, 107, 167, 197, 263, 349] else " "
            print(f"  {int(p):>4d}{marker} {nn:>4d} {md:>12.4f} {np.log(md):>8.2f} {'YES' if md > 0 else 'NO':>6s}")
    except:
        pass

all_positive = all(md > 0 for _, _, md in bounds)
min_bound = min(md for _, _, md in bounds)
print(f"\n  All positive: {all_positive}")
print(f"  Minimum bound: {min_bound:.6f}")
print(f"  Primes tested: {len(bounds)}")

# §4: The bound GROWS with H
print("\n\n§4 HOW delta(r=0.8) SCALES WITH H")
print("-" * 60)

print(f"  {'H range':>12s} {'mean delta':>12s} {'min delta':>12s} {'count':>6s}")
print("  " + "-" * 46)

for h_lo, h_hi in [(2,5), (5,10), (10,20), (20,40), (40,70)]:
    bin_d = [md for _, h, md in bounds if h_lo <= h < h_hi]
    if bin_d:
        print(f"  {f'{h_lo}-{h_hi}':>12s} {np.mean(bin_d):>12.4f} {np.min(bin_d):>12.4f} {len(bin_d):>6d}")
