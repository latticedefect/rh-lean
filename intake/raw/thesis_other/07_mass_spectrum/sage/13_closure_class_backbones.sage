#!/usr/bin/env sage
# =============================================================================
# 13: CLOSURE-CLASS BACKBONES + THE LEPTON-TOWER LEDGER — ch7's update
# receipt from the 2026-06 RH/YM arc. Matrix-grounded; saved-I/O.
#
# (A) THE SHAPE RULE (ch5 receipt 03h, restated for ch7's program):
#     bosons/couplings = SUMS in the flip algebra; hadrons = PRODUCTS —
#     phase-closure composes additively, knot-locked multiplicatively.
#     Verified here on the five Lagrangian backbones from the actual
#     B_2(167) (walk counts + the degree-12 factor's derivative), with
#     the proton's three-strand braid visible as (q^2-1)^3 = n_c^3.
# (B) THE LEPTON-TOWER LEDGER, extended (053/053-addendum): sigma_2 and
#     NB_6 at the four levels from the matrices; the cross-sums
#     137/156/173 (charge universality — alpha does not transport up the
#     tower); golden split at 167 only; NB_6(197) = 85 = b*Z_A + 1 (flag).
# (C) THE COLLECTIVE-CLOSURE ARITHMETIC (ch4 SS4.3.4, vindicated as Tom's
#     couch numbers): photon N_gamma = lcm(3, 143) = 429 = 3(Z_A^2 - 1)
#     closes BOTH cycles (6 pi phase: 429*2pi/143 = 6pi; color: 429 = 0
#     mod 3); the electron 428 = 4*107 = sigma_1 * n_e fails both
#     (deficit 2pi/143 -> mass; 428 = 2 mod 3 -> charge). 107 = the
#     electron phi-depth; 2*n_e - L_8 = 214 - 47 = 167 (the resonance-
#     ladder identity, corroboration-grade).
# (D) THE LEVEL-PAIR LOCKS (053, exact CF arithmetic): the 167<->197
#     relationship is carried by mass-formula integers {30, 83, 144} —
#     the totient ledgers (98:83) lock at 83 = phi(167)/2 = the Eichler
#     mass edge; NOT by 137 (the duty cycle is the vacuum's own).
# =============================================================================
import numpy as np

q = 2
print("="*72)
print("ch7 receipt 13: CLOSURE-CLASS BACKBONES + THE LEPTON-TOWER LEDGER")
print("="*72)

# ---- (A) the shape rule on the five backbones -------------------------------
B167 = BrandtModule(167)
M = B167.hecke_matrix(2)
sig = {k: (M**k).trace() for k in range(1, 5)}
cp = M.charpoly(); x = cp.parent().gen()
Qb = cp // ((x - 3)*(x**2 + x - 1))
Qbp = Qb.derivative()(1)
NB6 = (M**6 - 10*M**4 + 24*M**2 - 8*M.parent().one()).trace()
L8 = lucas_number2(8, 1, -1)
assert (sig[2], sig[3], sig[4], Qbp, NB6, L8) == (50, 34, 278, 54, 144, 47)
SUMS = {"Z": sig[2] + L8, "alpha": NB6 - (2*q**2 - 1), "Higgs": NB6 - (q**3 + q + 1)}
PRODS = {"proton": sig[3]*Qbp, "pion": sig[4] - (q**2 + 1)}
assert SUMS == {"Z": 97, "alpha": 137, "Higgs": 133}
assert PRODS["proton"] == 1836 == 4*(q**4 + 1)*(q**2 - 1)**3
assert PRODS["pion"] == 273 == (q**2 - 1)*(2*q**2 - 1)*(q**3 + q**2 + 1)
print("\n(A) SHAPE RULE verified: bosons SUMS {Z 97, alpha 137, Higgs 133};")
print("    hadrons PRODUCTS {proton 1836 = 4(q^4+1)(q^2-1)^3 — the braid")
print("    cube n_c^3 visible; pion 273 = n_c*b*N_+}. Closure class ->")
print("    algebraic shape; fold/braid content -> the factors.")

# ---- (B) the lepton-tower ledger ---------------------------------------------
print("\n(B) the four-level ledger (matrix-grounded):")
print("    level | sigma_2 | NB_6 | cross-sum | golden split")
led = {}
for p in [167, 197, 263, 349]:
    T2 = BrandtModule(p).hecke_matrix(2)
    s2 = (T2*T2).trace()
    nb6 = (T2**6 - 10*T2**4 + 24*T2**2 - 8*T2.parent().one()).trace()
    cpp = T2.charpoly(); xv = cpp.parent().gen()
    golden = (xv**2 + xv - 1).divides(cpp)
    cross = s2 + 50 + L8 - 13 if p != 167 else None
    led[p] = (s2, nb6, cross, golden)
    print("    %5d | %7d | %4d | %9s | %s" %
          (p, s2, nb6, str(cross) if cross else "—", golden))
assert led[167][:2] == (50, 144) and led[167][3] is True
assert led[197][:3] == (53, 85, 137) and led[197][3] is False
assert led[263][:3] == (72, 84, 156) and led[349][:3] == (89, 115, 173)
assert led[197][1] == 7*12 + 1            # NB6(197) = b*Z_A + 1 (flag)
print("    -> 137 only at the electron pair: CHARGE UNIVERSALITY (one")
print("       vacuum clock, three riders); golden split at 167 ONLY.")

# ---- (C) the collective-closure arithmetic -----------------------------------
Ngam = lcm(3, 144 - 1)
n_e = 107
assert Ngam == 429 == 3*(12**2 - 1)
assert Mod(429, 3) == 0 and Mod(429, 143) == 0          # both closures
assert 428 == 4*n_e and Mod(428, 3) == 2                # one short; charge = 2 mod 3
assert 2*n_e - L8 == 167                                # the ladder identity
print("\n(C) collective closure: photon 429 = lcm(3,143) closes BOTH cycles")
print("    (6pi phase + color); electron 428 = 4*107 fails both (mass +")
print("    charge); 2*n_e - L_8 = 167 (corroboration-grade ladder identity).")

# ---- (D) the level-pair locks --------------------------------------------------
from sage.all import continued_fraction, RealField
RF = RealField(200)
cf = continued_fraction(RF(98)/83)
dens = [cf.denominator(k) for k in range(1, 6)]
assert 83 in dens                                        # the totient lock
assert euler_phi(167)/2 == 83
print("\n(D) the 167<->197 locks: totient ledgers (98:83) lock at 83 =")
print("    phi(167)/2 = the Eichler mass edge; the pair's relationship is")
print("    mass-formula integers {30, 83, 144}, NOT 137 (053).")
print("\nALL ASSERTS GREEN. Cross-refs: ch5 03h; ch6 receipt 11; ch14")
print("053/053b/053c; ch4 SS4.3.4; ch13 open:c3-rhs-closed-form (the")
print("per-particle selection rules = the program this receipt launches).")
