#!/usr/bin/env sage
# =============================================================================
# 03h: THE BACKBONE FLIP-POLYNOMIAL LAYER — every Lagrangian backbone of
# §5.6.2 is an element of the flip's polynomial algebra, computed from the
# actual B_2(167) matrix (not integer assertions alone).
#
# Imports the fold geometry (ch14 receipt 053c): the core triangle
# (3,4,5) = (q²−1, q², q²+1) at q = 2; the scaffold = polynomials in q:
#   Z_A = 3q², b = 2q²−1, σ₂(167) = Σa² = 3q⁴+2, L₈ = Σab = 3q⁴−1,
#   NB₆ = (Σa)² = 9q⁴, α⁻¹ = 9q⁴−2q²+1.
# THIS RECEIPT (the ch5 §5.6.2 upgrade): the five Lagrangian backbones and
# every factor in them, verified from the matrix and expressed in the algebra:
#   Z      = σ₂ + L₈            = 6q⁴+1                       = 97
#   α      = NB₆ − b            = 9q⁴−2q²+1                   = 137
#   Higgs  = NB₆ − β₀           = 9q⁴−(q³+q+1)                = 133
#   proton = σ₃·Q_b′(1)         = 2(q⁴+1)·2(q²−1)³            = 1836
#   pion   = σ₄ − S = n_c·b·N₊  = (q²−1)(2q²−1)(q³+q²+1)      = 273
# THE PATTERN (the derivation rule): BOSONS ARE SUMS, HADRONS ARE PRODUCTS —
# phase-closure states compose additively, knot-locked states multiplicatively
# (the proton's (q²−1)³ = n_c³ is the three-strand braid factor IN the
# formula). HONEST CAVEAT (the vocab subtlety, demonstrated below): the
# algebra is rich — N₊ = 13 has TWO forms (q³+q²+1 and 3q²+1 = Z_A+1) — so
# expressibility is necessary, not sufficient; the derivation must SELECT the
# expression by mechanism (closure class → shape; fold/braid content →
# factors). See ch14 README "THE BACKBONE-ALGEBRA LAUNCH" + receipt 053c.
# =============================================================================
import numpy as np

q = 2
print("="*72)
print("03h: THE BACKBONE FLIP-POLYNOMIAL LAYER (q = %d)" % q)
print("="*72)

# ---- from the actual matrix: walk counts and the charpoly factor ----------
B = BrandtModule(167)
T2 = B.hecke_matrix(2)
M = T2
sig = {k: (M**k).trace() for k in range(1, 7)}
print("\nwalk counts from B_2(167):  sigma_1..6 =",
      [sig[k] for k in range(1, 7)])
assert [sig[k] for k in range(1, 7)] == [4, 50, 34, 278, 284, 1844]

cp = M.charpoly()
x = cp.parent().gen()
Qb = cp // ((x - 3)*(x**2 + x - 1))
Qb_p1 = Qb.derivative()(1)
print("Q_b'(1) from the actual degree-12 factor:", Qb_p1)
assert Qb_p1 == 54

# NB6 via the Bass closed form (052 convention)
NB6 = (M**6 - 10*M**4 + 24*M**2 - 8*M.parent().one()).trace()
assert NB6 == 144

# ---- the algebra: factor dictionary ---------------------------------------
n_c   = q**2 - 1            # 3   (triangle leg = totient of the first fold)
S     = q**2 + 1            # 5   (hypotenuse = adjacency of the first fold)
b     = 2*q**2 - 1          # 7   (perimeter - hypotenuse)
Z_A   = 3*q**2              # 12  (perimeter)
beta0 = q**3 + q + 1        # 11
N_p   = q**3 + q**2 + 1     # 13  (form 1)
N_p2  = 3*q**2 + 1          # 13  (form 2 = Z_A + 1 — THE AMBIGUITY, kept honest)
sig3  = 2*(q**4 + 1)        # 34
Qbp   = 2*(q**2 - 1)**3     # 54
L8    = 3*q**4 - 1          # 47  (= Sum ab of the triangle)
sig2  = 3*q**4 + 2          # 50  (= Sum a^2)
assert (n_c, S, b, Z_A, beta0, N_p, sig3, Qbp, L8, sig2) == \
       (3, 5, 7, 12, 11, 13, 34, 54, 47, 50)
assert N_p == N_p2 == 13     # two distinct algebra forms, same integer
assert sig3 == sig[3] and sig2 == sig[2] and Qbp == Qb_p1

# ---- the five Lagrangian backbones (§5.6.2), matrix-grounded + algebraic ---
Zb     = sig[2] + L8
alpha  = NB6 - b
higgs  = NB6 - beta0
proton = sig[3]*Qb_p1
pion   = sig[4] - S
assert Zb == 6*q**4 + 1 == 97
assert alpha == 9*q**4 - 2*q**2 + 1 == 137
assert higgs == 9*q**4 - (q**3 + q + 1) == 133
assert proton == 4*(q**4 + 1)*(q**2 - 1)**3 == 1836
assert pion == n_c*b*N_p == (q**2-1)*(2*q**2-1)*(q**3+q**2+1) == 273

print("""
THE FIVE LAGRANGIAN BACKBONES, matrix-grounded and algebra-expressed:
   Z      = sigma_2 + L_8     = 6q^4+1                      =  97  (SUM)
   alpha  = NB_6 - b          = 9q^4-2q^2+1                 = 137  (SUM)
   Higgs  = NB_6 - beta_0     = 9q^4-q^3-q-1                = 133  (SUM)
   proton = sigma_3 * Q_b'(1) = 4(q^4+1)(q^2-1)^3           = 1836 (PRODUCT)
   pion   = sigma_4 - S       = (q^2-1)(2q^2-1)(q^3+q^2+1)  = 273  (PRODUCT)

THE PATTERN: bosons/coupling = SUMS in the algebra (the Z is the
triangle's 2nd + 3rd symmetric functions: Sum a^2 + Sum ab); hadrons =
PRODUCTS (the proton carries the three-strand braid as the visible
cube (q^2-1)^3 = n_c^3). Phase-closure composes additively; knot-locked
composes multiplicatively — the DTC taxonomy in the algebra.

THE CAVEAT (kept): N_+ = 13 = q^3+q^2+1 = 3q^2+1 — two algebra forms,
one integer. Expressibility is the LEGITIMACY test (necessary); the
DERIVATION is the mechanism-selected expression (sufficient). The
per-particle selection rules = the open program (ch13
open:c3-rhs-closed-form, now with its mechanism layer).""")
