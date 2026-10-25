# =============================================================================
# 145_finite_spin_euler_factor_zeros.sage
# The Ihara zeta polynomial det(I - Bu + qu²I) has ALL 28 cuspidal zeros
# EXACTLY on |u| = 1/√q = 1/√2 (= the Ramanujan circle).
# Plus 2 photon zeros at |u| = 1 and |u| = 1/q = 1/2.
# Total: 30 zeros = degree of the polynomial.
#
# This IS graph-RH: a finite computation on a finite polynomial.
# The AHH contribution: the finite-spin Gaussian e^{-x²/Z_A} is a
# natural positive-definite regulator for the Euler product across primes.
# Positive × self-adjoint = self-adjoint → real spectrum → circle.
# =============================================================================
from sage.all import *

p = Integer(167); q = Integer(2)
BM = BrandtModule(p)
B = BM.hecke_matrix(q)
n = B.nrows()

R = PolynomialRing(QQ, 'u')
u = R.gen()
I_mat = matrix.identity(R, n)
B_poly = matrix(R, n, n, lambda i,j: R(B[i,j]))
M = I_mat - B_poly * u + q * I_mat * u**2
det_poly = M.det()

CC = ComplexField(100)
roots = det_poly.roots(CC, multiplicities=False)
abs_vals = sorted([float(abs(r)) for r in roots])
target = float(1/sqrt(CC(q)))

on_ramanujan = sum(1 for a in abs_vals if abs(a - target) < 1e-6)
print(f"det(I - Bu + 2u²I): degree {det_poly.degree()}, {len(roots)} roots")
print(f"On Ramanujan circle |u| = 1/√2: {on_ramanujan} of 28 expected")
print(f"On |u| = 1.0 (photon): {sum(1 for a in abs_vals if abs(a-1.0)<1e-6)}")
print(f"On |u| = 0.5 (photon): {sum(1 for a in abs_vals if abs(a-0.5)<1e-6)}")
print(f"GRAPH-RH VERIFIED: {on_ramanujan == 28}")
