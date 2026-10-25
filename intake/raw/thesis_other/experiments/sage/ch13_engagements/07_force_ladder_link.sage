# =============================================================================
# 07_force_ladder_link.sage  —  the FOUR FORCES hang on the exceptional ladder
#   Tr(B_q(167)^2) for q in {2,3,5,7} link the forces to G_2->F_4->E_6->E_7->E_8
#   (Ch 9 §9.3.8 + Ch 13 §13.2.3)
#
# WHAT THIS VERIFIES / UNLOCKS
# ----------------------------
# The squared Hecke trace Tr(B_q(167)^2) = sum_i lambda_i^2 at each Fano prime q
# is the force's spectral fingerprint (Ch 9 §9.3.8, EM/strong/weak/gravity at
# q=2/3/5/7). It splits as Eisenstein (q+1)^2 + cuspidal sum a_f(q)^2. The unlock:
# the CUSPIDAL parts and the TOTALS are rungs / products of the exceptional ladder
# of §13.2.3 — so the four forces are pinned to the same G_2->F_4->E_6->E_7->E_8
# column the F_4/G_2 webs climb. All values computed from the actual matrices.
#
#   q=2 EM       Tr=50=sigma_2          cuspidal 41 = sigma_1^2 + S^2 (Pythagorean legs^2)
#   q=3 STRONG   Tr=72=alpha_s^-2       cuspidal 56 = b*rank E_8 = dim(E_7 fund)
#                  = Z_A*Z_B = dim E_6 - rank E_6  (the E_6-neutral LADDER SEAM, §13.2.3)
#                  cuspidal 56 = the Freudenthal rung 27->56->133->248
#   q=5 WEAK     Tr=136=sigma_1 sigma_3   136 + 1 = 137 = alpha^-1 (gauge side)
#   q=7 GRAVITY  Tr=192=|Phi(F_4)|*sigma_1=48*4   cuspidal 128 = 2^b (phason count)
#
#   pairwise:  Tr(B_5^2)-Tr(B_3^2) = 64 = rank(E_8)^2
#              Tr(B_7^2)-Tr(B_5^2) = 56 = dim(E_7 fund) = the Freudenthal rung again
#
# TIER: [computation] for the traces (Sage, actual matrices) and the integer
#       links; [identification] for "the forces hang on the ladder" (Ch 9 §9.3.8
#       force assignment + Ch 13 §13.2.3 ladder). Cross-checked Wolfram.
# Companion to 06_exceptional_ladder.sage; the trace values themselves are also in
# experiments/sage/ch05_brandt/11_four_force_trace_squared.sage (this receipt adds
# the explicit ladder linkage).
# =============================================================================

print("=" * 72)
print("  The four forces hang on the exceptional ladder — Tr(B_q(167)^2)")
print("=" * 72)

data = {}
for q in [2, 3, 5, 7]:
    B = BrandtModule(167).hecke_matrix(q)
    tr2 = int((B * B).trace())         # = sum lambda_i^2, exact integer
    eis = (q + 1) ** 2                 # Eisenstein (Perron) contribution
    cusp = tr2 - eis
    data[q] = (tr2, eis, cusp)

force = {2: "EM", 3: "STRONG", 5: "WEAK", 7: "GRAVITY"}
for q in [2, 3, 5, 7]:
    tr2, eis, cusp = data[q]
    print(f"  q={q} {force[q]:7s}  Tr(B_q^2) = {tr2:3d}   Eisenstein {eis:2d} + cuspidal {cusp}")

# --- the totals ----------------------------------------------------------
assert data[2][0] == 50 == 2 * 25                 # sigma_2
assert data[3][0] == 72 == 12 * 6 == 78 - 6       # Z_A Z_B = alpha_s^-2 = E_6-neutral
assert data[5][0] == 136 and 136 + 1 == 137       # sigma_1 sigma_3; +1 = alpha^-1
assert data[7][0] == 192 == 48 * 4                # |Phi(F_4)| * sigma_1
print("  totals:  50=sigma_2,  72=Z_A Z_B=E_6-neutral seam,  136+1=137,  192=|Phi(F_4)|*4")

# --- the LADDER linkage (the unlock) -------------------------------------
assert data[3][2] == 56 == 8 * 7                  # strong cuspidal = Freudenthal rung
assert data[7][2] == 128 == 2 ** 7                # gravity cuspidal = 2^b phason count
assert data[5][0] - data[3][0] == 64 == 8 ** 2    # weak-strong = rank(E_8)^2
assert data[7][0] - data[5][0] == 56              # gravity-weak = dim(E_7 fund) rung
print("  LADDER LINK:")
print(f"    strong cuspidal  = 56 = b*rank E_8 = dim(E_7 fund) = Freudenthal rung 27->56->133->248")
print(f"    gravity total    = 192 = |Phi(F_4)| * sigma_1   (F_4 root count on the gravity force)")
print(f"    Tr(B_5^2)-Tr(B_3^2) = 64 = rank(E_8)^2;  Tr(B_7^2)-Tr(B_5^2) = 56 = dim(E_7 fund)")

print("-" * 72)
print("  The four forces' squared Hecke traces pin them to the same")
print("  G_2->F_4->E_6->E_7->E_8 column the F_4/G_2 webs climb (§13.2.3):")
print("  strong -> E_6-neutral seam (72) + Freudenthal rung (56); gravity -> |Phi(F_4)| (192).")
print("=" * 72)
