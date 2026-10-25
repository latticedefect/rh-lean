# =============================================================================
# 17_chiral_arrow_square_positivity.sage — the chiral arrow at B_2(167): what is real,
#   and the honest negative on "chirality supplies the Weil positivity." (issue 0006)
#
# CONTEXT (issue 0006): the open RH residue is the Eisenstein/zeta spine — the one sector
#   with no Ramanujan bound. Tom's lead: "the chiral arrow works in our favour" for the
#   Weil/Li positivity (fresh_derivation/140, scripts 21/22/24/26/27). This receipt tested
#   whether the chirality (B != B^T) supplies that positivity. CLEAN RUN (gated on the known
#   sigma_1=Tr[B]=4, sigma_2=Tr[B^2]=50 of fresh_start/15; both gates pass):
#
# VERIFIED & REAL [computation]:
#   * B_2(167) raw hop matrix is NON-symmetric: B != B^T. The chiral arrow is real.
#   * Tr[B^2]   = 50 = sigma_2   (gate, cross-checked vs fresh_start/15).
#   * Tr[B B^T] = 55 = S * beta_0 = 5 * 11.
#   * chiral gap Tr[B B^T] - Tr[B^2] = 5 = S  (the golden / ramified prime).
#
# HONEST NEGATIVE — the chirality does NOT supply the Weil positivity:
#   * BOTH B^2 and B B^T are positive-semidefinite (min eig ~ +0.004 each). B^2 is PSD because
#     B's eigenvalues are real (cuspidal in [-2.55,2.64] + Eisenstein 3), so B^2's eigenvalues
#     are their squares >= 0. So there is NO "indefinite naive square vs positive chiral round
#     trip" dichotomy — both are positive. The chiral arrow contributes the clean integer S,
#     not a positivity lever.
#   * The genuinely INDEFINITE object is the HECKE square T_4 = lambda^2 - q (min ~ -2), and
#     that indefiniteness is a Deligne/Ramanujan fact, INDEPENDENT of the chirality.
#   * Therefore the earlier "arrow of time = the Weil-positivity source = the lift" reading is
#     RETRACTED. What remains: a verified integer identity (chiral gap = S) and the structural
#     fact that zeta is the trivial factor of the Rankin-Selberg square L(f x f) = zeta * L(Sym^2 f).
#
# TIER: [computation] for the verified integers (gated clean run); the chiral-positivity lift
#   reading is RETRACTED. The lift itself is unchanged: the open Connes-Deninger-Meyer
#   identification of the Weil explicit functional (issue 0006). NOT a proof, and not even a
#   live positivity lead anymore — an honest integer observation + a retraction.
# =============================================================================

from sage.all import BrandtModule, CDF

B = BrandtModule(167).hecke_matrix(2); Bt = B.transpose()
s1, s2 = B.trace(), (B*B).trace()
print("GATE  Tr[B]==4 (sigma1):", s1 == 4, " | Tr[B^2]==50 (sigma2):", s2 == 50,
      "   <- both must be True or the run is garbled")
print("chiral  B != B^T :", B != Bt)
trBBt = (B*Bt).trace()
print(f"Tr[B B^T] = {trBBt}  (== 55 = S*beta_0):", trBBt == 55)
print(f"chiral gap Tr[B B^T]-Tr[B^2] = {trBBt - s2}  (== 5 = S):", (trBBt - s2) == 5)
mBBt = min(float(e) for e in (B*Bt).eigenvalues())
mB2  = min(float(e.real()) if hasattr(e,'real') else float(e) for e in (B*B).eigenvalues())
print(f"B B^T PSD? {mBBt >= -1e-9} (min {round(mBBt,4)})   B^2 PSD? {mB2 >= -1e-9} (min {round(mB2,4)})  <- BOTH positive")
cusp = [e for e in (CDF(x) for x in B.eigenvalues()) if abs(e-3) > 1e-6]
sym2 = [float((e*e-2).real()) for e in cusp]
print(f"Hecke square lambda^2-q indefinite? {min(sym2) < 0} (min {round(min(sym2),3)}) -- a Deligne fact, not chirality")
print("VERDICT: chiral gap = S (real); chirality does NOT give positivity (B^2 already PSD); lift unchanged.")
