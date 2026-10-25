#!/usr/bin/env sage
"""
Verification script 05: Ihara zeta roots on the Ramanujan circle.

Reproduces: proof.md Section 9.1 (all cuspidal roots on |u| = 1/sqrt(2)).
"""
from sage.all import *
import math

print("=" * 70)
print("SCRIPT 05 — IHARA ZETA ROOTS")
print("=" * 70)

q = 2
target_radius = 1.0 / math.sqrt(q)

primes_to_test = [23, 67, 107, 167, 197, 263, 359, 431, 571, 661]

print("\n  Target: cuspidal roots on |u| = 1/sqrt(%d) = %.6f\n" % (q, target_radius))
print("  %6s  %4s  %6s  %6s  %12s" %
      ("p", "dim", "cusp", "on_R", "max_deviation"))
print("  " + "-" * 45)

for p in primes_to_test:
    B = BrandtModule(p)
    T2 = B.hecke_matrix(2)
    dim = T2.nrows()
    I_mat = matrix(ZZ, dim, dim, 1)

    R_poly = PolynomialRing(QQ, 'u')
    u = R_poly.gen()
    M = I_mat - T2 * u + q * u**2 * I_mat
    ihara_poly = M.det()

    roots = ihara_poly.roots(CC, multiplicities=False)

    n_cusp = 0
    n_on_R = 0
    max_dev = 0.0

    for r in roots:
        r_abs = float(abs(r))
        if abs(r_abs - 1.0/(q+1)) < 0.05 or abs(r_abs - 1.0) < 0.05 or abs(r_abs - 1.0/q) < 0.05:
            continue
        n_cusp += 1
        dev = abs(r_abs - target_radius)
        if dev < 0.01:
            n_on_R += 1
        max_dev = max(max_dev, dev)

    print("  %6d  %4d  %6d  %6d  %12.2e" % (p, dim, n_cusp, n_on_R, max_dev))

print("\n" + "=" * 70)
print("SCRIPT 05 COMPLETE")
print("=" * 70)
