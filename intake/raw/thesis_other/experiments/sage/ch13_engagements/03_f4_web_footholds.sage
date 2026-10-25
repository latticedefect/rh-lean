# =============================================================================
# 03_f4_web_footholds.sage  —  the F_4 / G_2 web behind the central open problem
#                              (Chapter 13 §13.2, orbit-b -> F_4(26))
#
# WHAT THIS VERIFIES
# ------------------
# The framework's single deepest open problem is the orbit-b -> F_4(26) matter
# bridge (the Hecke-equivariant map from the degree-12 orbit-b sector of B_2(167)
# to the 26-dim fundamental of F_4). The eigenvalue match (T3/T5/T7 = 11/34/83)
# and the S_12-Galois primitivity are receipted elsewhere (01_*). This receipt
# CONSOLIDATES the scattered *integer footholds* for F_4 (and its E_8 -> F_4 x G_2
# partner G_2) that appear across Ch 5, 12, 13 — so the open problem's evidence
# base sits in one verified place rather than as one-line mentions.
#
# The exceptional branching E_8 -> F_4 x G_2 underlies all of it: F_4 carries the
# MATTER side (orbit-b -> 26-dim fundamental), G_2 the GAUGE side (genus 14 = dim
# G_2; SU(3)_C = Stab_{G_2}). The footholds:
#
#   (1) Lie data:  |Phi(F_4)| = 48,  dim F_4 = 52,  dim(F_4 fund) = 26;
#                  |Phi(G_2)| = 12,  dim G_2 = 14,  rank G_2 = 2;  |Phi(E_8)| = 240.
#   (2) Gravity depth, two readings:  214 = 2*n_e = 240 - 26
#                  = |Phi(E_8)| - dim(F_4)_fund  (gravity compresses every E_8 root
#                  EXCEPT the 26 that ARE matter; Ch 12 §12.3).
#   (3) Brandt determinant:  det B_2(197) / 3 = 52 = dim F_4  (Ch 12 §12.5.1).
#   (4) Class-number sum:  sum_p h(Q(sqrt(-p))) = 48 = |Phi(F_4)|  over the four
#                  framework primes {167,197,263,349}  (the "48 three ways", §12.1.3).
#   (5) The cuspidal split:  dim S_2(Gamma_0(167)) = 14 splits as
#                  (orbit-a, orbit-b) = (2, 12) = (rank G_2, |Phi(G_2)|)  (Ch 5 §5.4.2),
#                  with orbit-a = the golden factor T^2+T-1 and orbit-b the deg-12
#                  S_12 matter sector.
#
# TIER: [theorem]/[computation] for every integer identity below (Lie theory +
#       Sage class numbers + Brandt charpoly factorization); [identification] for
#       the "these are footholds for the orbit-b -> F_4(26) bridge" reading
#       (the bridge itself is Open Problem orbit-b-F4-bridge-full).
# Cross-checked in Wolfram for the Lie dimensions (see report).
# =============================================================================

print("=" * 70)
print("  The F_4 / G_2 web — integer footholds for orbit-b -> F_4(26)")
print("=" * 70)

# --- (1) Lie data ---------------------------------------------------------
roots = {g: len(RootSystem([g[0], g[1]]).root_lattice().roots())
         for g in [('F',4), ('G',2), ('E',8)]}
phi_F4, phi_G2, phi_E8 = roots[('F',4)], roots[('G',2)], roots[('E',8)]
rank_F4, rank_G2, rank_E8 = 4, 2, 8
dim_F4, dim_G2, dim_E8 = phi_F4 + rank_F4, phi_G2 + rank_G2, phi_E8 + rank_E8  # adjoint
F4 = WeylCharacterRing("F4")
fund_degs = sorted([F4(w).degree() for w in F4.fundamental_weights()])
dim_F4_fund = min(fund_degs)   # 26, the minimal faithful rep

assert (phi_F4, dim_F4, dim_F4_fund) == (48, 52, 26)
assert (phi_G2, dim_G2, rank_G2)    == (12, 14, 2)
assert phi_E8 == 240
print(f"  (1) F_4: |Phi|={phi_F4}, dim={dim_F4}, fund={dim_F4_fund}   "
      f"(fund reps {fund_degs})")
print(f"      G_2: |Phi|={phi_G2}, dim={dim_G2}, rank={rank_G2}        E_8: |Phi|={phi_E8}")

# --- (2) gravity depth: 214 = 2*n_e = 240 - 26 ----------------------------
n_e = 107
assert 2 * n_e == phi_E8 - dim_F4_fund == 214
print(f"  (2) gravity depth 214 = 2*n_e = {phi_E8} - {dim_F4_fund} = "
      f"|Phi(E_8)| - dim(F_4)_fund   [gravity compresses all-but-the-matter-core]")

# --- (3) det B_2(197)/3 = 52 = dim F_4 ------------------------------------
det197 = BrandtModule(197).hecke_matrix(2).det()
assert det197 == 156 and det197 // 3 == dim_F4
print(f"  (3) det B_2(197) = {det197},  det/3 = {det197//3} = dim F_4")

# --- (4) class-number sum = 48 = |Phi(F_4)| -------------------------------
hs = [QuadraticField(-p).class_number() for p in [167, 197, 263, 349]]
assert sum(hs) == phi_F4
print(f"  (4) h(Q(sqrt-p)) for p in 167,197,263,349 = {hs}, "
      f"sum = {sum(hs)} = |Phi(F_4)|")

# --- (5) cuspidal split (2,12) = (rank G_2, |Phi(G_2)|) -------------------
B = BrandtModule(167).hecke_matrix(2)
cp = B.charpoly()
facs = cp.factor()
degs = sorted([f.degree() for (f, m) in facs for _ in range(m)])
Tvar = cp.variables()[0]
has_golden = any(f == Tvar**2 + Tvar - 1 for (f, m) in facs)   # orbit-a
has_deg12  = any(f.degree() == 12 and f.is_irreducible() for (f, m) in facs)  # orbit-b
assert degs == [1, 2, 12]                      # Eisenstein(1) + orbit-a(2) + orbit-b(12)
assert has_golden and has_deg12
assert (2, 12) == (rank_G2, phi_G2)
print(f"  (5) charpoly B_2(167) factor degrees = {degs} "
      f"(Eisenstein 1 + orbit-a 2 + orbit-b 12)")
print(f"      orbit-a = T^2+T-1 (golden): {has_golden};  orbit-b = irreducible deg 12: {has_deg12}")
print(f"      cuspidal split (orbit-a, orbit-b) = (2, 12) = (rank G_2, |Phi(G_2)|)")

print("-" * 70)
print("  ALL F_4/G_2 FOOTHOLDS VERIFIED.  The orbit-b -> F_4(26) bridge has 5")
print("  independent integer footholds; the full-prime equivalence remains open")
print("  (Open Problem orbit-b-F4-bridge-full).")
print("=" * 70)
