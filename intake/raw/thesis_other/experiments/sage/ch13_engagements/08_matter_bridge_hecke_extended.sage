# =============================================================================
# 08_matter_bridge_hecke_extended.sage  —  extend the orbit-b -> F_4(26) bridge
#   eigenvalue match from 3 primes to 5 (Ch 8 §8.6, Ch 13 §13.2)
#
# WHAT THIS VERIFIES / EXTENDS
# ----------------------------
# The framework's central open problem is the orbit-b -> F_4(26) matter bridge:
# the Gross-Eichler harmonic theta correspondence (degree-0 theta = weight-2
# orbit-b  ->  degree-2 theta = weight-4 F_4(26)), a Hecke-equivariant
# harmonic-degree shift. "Closed at eigenvalue level" was previously the T_3/T_5/T_7
# trace match (11/34/83); the full-equivalence proof at ALL primes is OPEN.
#
# This receipt (a) INDEPENDENTLY confirms the F_4(26) target as the unique degree-26
# weight-4 newform orbit at level 167 — the new cuspidal space is exactly
# dim 41 = 15 + 26 (degree-15 excluded, degree-26 = F_4(26)) — and (b) EXTENDS the
# Hecke-trace match from 3 primes to 5: T_11 and T_13 are computed for the first time
# and are STILL framework integers. Each additional matched prime is Chebotarev-style
# evidence for the (still-open) full equivalence.
#
#   T_3  = 11  = beta_0                         (matter prime / gluon coeff)
#   T_5  = 34  = sigma_3 = Tr(B_2(167)^3)       (the 3-walk count)
#   T_7  = 83  = b^2 + sigma_3 = 49 + 34        (same 83 as the C_3 g-2 cross-term)
#   T_11 = 93  = n_c * 31  = 3 * 31             (31 = 11th Ogg/supersingular prime)   [NEW]
#   T_13 = 222 = Z_B * (Z_B^2 + 1) = 6 * 37     (37 = Z_B^2+1, the strange/electron const) [NEW]
#
# TIER: [theorem]/[computation] for the weight-4 newform decomposition and the five
#       Hecke traces (Sage modular symbols); [identification] for the framework-integer
#       readings and the "orbit-b IS this, via the harmonic-degree shift" bridge.
# WHAT THIS DOES NOT DO: it does not prove the full equivalence — that needs the
#       Gross-Eichler theta lift to be Hecke-equivariant at ALL primes (a general
#       theorem), not a prime-by-prime check. This is evidence, not proof
#       (Open Problem orbit-b-F4-bridge-full, Ch 13 §13.2).
# =============================================================================

print("=" * 72)
print("  orbit-b -> F_4(26) bridge — eigenvalue match extended 3 -> 5 primes")
print("=" * 72)

# weight-4, level 167, new cuspidal subspace (sign=1 is enough for the Hecke traces)
M = ModularSymbols(167, 4, sign=1).cuspidal_subspace().new_subspace()
dim = M.dimension()
orbits = sorted([d.dimension() for d in M.decomposition()])
print(f"  dim S_4^new(Gamma_0(167)) = {dim};  Galois-orbit degrees = {orbits}")
assert dim == 41 and orbits == [15, 26], "expected 41 = 15 (excluded) + 26 (F_4(26))"
print("  => 41 = 15 + 26: the degree-26 orbit IS F_4(26) (degree-15 excluded)")

F4 = [d for d in M.decomposition() if d.dimension() == 26][0]
traces = {l: int(F4.hecke_operator(l).trace()) for l in [3, 5, 7, 11, 13]}
print(f"  F_4(26) Hecke traces: {traces}")

# the framework-integer readings
assert traces[3]  == 11                       # beta_0
assert traces[5]  == 34                        # sigma_3
assert traces[7]  == 83  == 7**2 + 34          # b^2 + sigma_3
assert traces[11] == 93  == 3 * 31             # n_c * (11th Ogg prime)            NEW
assert traces[13] == 222 == 6 * 37 == 6*(6**2+1)  # Z_B * (Z_B^2+1)               NEW
print("  readings: 11=beta_0, 34=sigma_3, 83=b^2+sigma_3,")
print("            93 = n_c*31 (31 = 11th Ogg prime)            [NEW]")
print("            222 = Z_B*(Z_B^2+1) = 6*37 (37 = Z_B^2+1)    [NEW]")

print("-" * 72)
print("  PREVIOUSLY: 3 matched primes (T_3/T_5/T_7).  NOW: 5 (T_11, T_13 added),")
print("  all framework integers.  The full-prime equivalence (Gross-Eichler theta")
print("  lift Hecke-equivariant at ALL l) remains OPEN — this is evidence, not proof.")
print("=" * 72)
