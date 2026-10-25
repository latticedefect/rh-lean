# =============================================================================
# Chapter 5 §5.3 / Chapter 6 §6.2 — NB_6(167) = 144 from FIRST PRINCIPLES,
# two independent routes, and the α⁻¹ = 137 leak-rate decomposition.
# =============================================================================
#
# THE POINT (first-principles, not vocabulary density)
# ----------------------------------------------------
# α⁻¹'s leading integer 137 = NB_6 − b = 144 − 7 is NOT "137 happens to be a
# framework integer." It is a derived leak rate:
#   - NB_6 = 144 = the number of closed non-backtracking 6-step walks on the
#     supersingular isogeny graph at level 167 (the cell's smallest non-trivial
#     closed-loop excitation — the "echo count" of the EM-shear cavity);
#   - b = 7 = the Fano frustration (7 octonion imaginary units / 7 Fano lines
#     that cannot close coherently under the FCC packing);
#   - of the 144 coherent 6-walks, 137 close and propagate (become photons) while
#     7 get stuck in the Fano frustration — so α⁻¹ = 137 is the cavity's
#     coherent-echo count, the fraction that leaks out as the photon.
# This is the "Fano is the resolved photon" reading: the photon is the λ=3
# Eisenstein orbit (the inscribed Fano circle), and the Fano frustration is
# exactly the b=7 modes removed from the 144-cavity to give 137.
#
# 144 IS FORCED — two independent routes computed here (a third, the
# Eichler–Jacquet-Langlands–Ihara–Chebyshev CM-trace route, is in
# fresh_derivation/700_moonshine/23_cm_to_e8_bijection.sage):
#   ROUTE A (Brandt non-backtracking): NB_6 = Tr p_6(B₂(167)), p_k the
#           Bass–Hashimoto / Chebyshev non-backtracking polynomials at q=2.
#   ROUTE C (E₈ geometry): the 4th moment Σ_β (α·β)⁴ over the 240 E₈ roots,
#           for a fixed root α, equals 144 (the Bannai–Sloane 7-design 4-moment).
#
# Both give 144 = Z_A² = M₄(E₈ central shell). Two structurally unrelated
# computations — graph walks vs lattice geometry — land on the same integer.
#
# TIER: computation-grade (exact integer arithmetic, two independent routes);
# the "leak-rate / coherent-photon" reading is identification-grade.
# =============================================================================

print("=" * 70)
print("NB_6(167) = 144 from first principles — two independent routes")
print("=" * 70)

# --- ROUTE A: Brandt non-backtracking 6-walk count -------------------------
# Bass–Hashimoto non-backtracking recursion at q = 2 (the qubit/Hashimoto
# regularity parameter): p_0 = I, p_1 = B, p_k = B·p_{k-1} − q·p_{k-2}.
# NB_k = Tr(p_k) counts closed non-backtracking k-walks. (Contrast Tr(B^k),
# the WITH-backtracking count σ_k; e.g. σ_6 = 1844 ≠ NB_6 = 144.)
B = BrandtModule(167).hecke_matrix(2)
I = identity_matrix(ZZ, 15)
q = 2
p = [I, B]
for k in range(2, 7):
    p.append(B * p[k-1] - q * p[k-2])
NB = [ZZ(p[k].trace()) for k in range(7)]
print("\n[Route A] NB_k = Tr(p_k(B₂(167))), Bass–Hashimoto q=2:")
print("  NB_0..6 =", NB)
assert NB[1:] == [4, 20, 18, 38, 60, 144], "NB_k vector mismatch"
assert NB[6] == 144, "NB_6 must be 144"
print("  -> NB_6 = %d = Z_A^2 = %d  (confirmed)" % (NB[6], 12**2))

# The Eisenstein (photon) eigenvalue 3 contributes p_k(3) = 2^{k+1} − 1 to each
# NB_k; subtracting it gives the cuspidal (matter) non-backtracking count.
cusp = [NB[k] - (2**(k+1) - 1) for k in range(7)]
print("  cuspidal NB_k = NB_k − (2^{k+1}−1):", cusp, " (cusp-NB_6 = %d = H(197))" % cusp[6])

# --- ROUTE C: E₈ root 4-moment ---------------------------------------------
# Build the 240 E₈ roots (norm² = 2): 112 integer {±e_i±e_j} + 128 half-integer
# (even number of minus signs). For a fixed root α, the design 4-moment
# Σ_β (α·β)⁴ over all 240 roots equals 144 — a property of the E₈ root system
# as a spherical 7-design (Bannai–Sloane), independent of any Brandt structure.
import itertools
roots = []
for i in range(8):
    for j in range(i+1, 8):
        for si in (1, -1):
            for sj in (1, -1):
                v = [0]*8; v[i] = si; v[j] = sj
                roots.append(vector(QQ, v))
for signs in itertools.product((1, -1), repeat=8):
    if signs.count(-1) % 2 == 0:
        roots.append(vector(QQ, [QQ(s)/2 for s in signs]))
assert len(roots) == 240, "must have 240 E₈ roots"
alpha = roots[0]
m4 = sum((alpha.dot_product(b))**4 for b in roots)
print("\n[Route C] Σ_β (α·β)⁴ over 240 E₈ roots, α fixed:")
print("  Σ_β (α·β)⁴ = %d = %s" % (m4, factor(m4)))
assert m4 == 144, "E₈ root 4-moment must be 144"
print("  -> 144 = 2^4·3^2 (Bannai–Sloane 7-design 4-moment), independent of Brandt.")

# --- The leak-rate decomposition -------------------------------------------
b = 7
print("\n[Leak rate] α⁻¹ leading integer:")
print("  NB_6 − b = %d − %d = %d = α⁻¹ leading integer" % (NB[6], b, NB[6] - b))
assert NB[6] - b == 137
print("  137 coherent 6-walks propagate (photons); %d Fano-frustrated stay stuck." % b)

print("\n" + "=" * 70)
print("144 forced two ways (Brandt NB_6 = E₈ 4-moment); α⁻¹ = 144 − 7 = 137.")
print("=" * 70)
