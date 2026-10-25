# =============================================================================
# Chapter 5 §5.1 — Construction of the Brandt matrix B_2(167)
# =============================================================================
#
# WHAT THIS COMPUTES
# ------------------
# The framework's primary operator: the Brandt matrix B_2(167) — the 2-isogeny
# adjacency on the 15 supersingular elliptic curves modulo the prime 167. This
# is a 15x15 integer matrix, 3-regular (each supersingular curve has exactly
# q+1 = 3 two-isogeny neighbours).
#
# WHY IT MATTERS (framework context)
# ----------------------------------
# B_2(167) IS the framework's Hamiltonian (Chapter 5 §5.5: H = 3I - B_2). Its
# spectrum carries the Standard Model: the Eisenstein top eigenvalue lambda = 3
# is the photon mode (the [111] time axis, the lattice light-speed); the
# cuspidal eigenvalues bounded by the Ramanujan-Deligne ceiling 2*sqrt(2) give
# the mass gap; the characteristic polynomial factors as
#       charpoly = (T - 3)(T^2 + T - 1)Q_b(T)
# into photon + golden (orbit-a) + wild matter (orbit-b) sectors (verified in
# script 03_qb_galois_group.sage).
#
# This script constructs B_2(167) via SageMath's BrandtModule (Pizer's algorithm
# on the quaternion algebra B(167, infinity)), independent of the LMFDB
# database. The construction matches the Deuring-correspondence reading: the
# 15 ideal classes <-> 15 supersingular j-invariants (script 02), and the
# matrix entries count degree-2 isogenies / degree-2 ideal elements.
#
# Lean cross-reference: lean/Framework/Brandt/SupersingularCurveCount.lean
#   (supersingularCount167 = 15; eichler_deuring_at_167: 15 = floor(167/12) + 2).
# Legacy reference: paper_gold/verification/01_brandt_foundation.sage.
#
# TIER: theorem-grade (the matrix is a deterministic computation; the integer
# entries are exact). The IDENTIFICATION of this matrix as the universe's
# Hamiltonian is identification-grade (Chapter 5 §5.5).
# =============================================================================

p = 167

# --- Construct the Brandt module and the level-2 Hecke operator -------------
# BrandtModule(p) builds the Brandt module for the quaternion algebra ramified
# at p and infinity. Its dimension is the class number h_ss(p) = number of
# supersingular curves over GF(p^2).
B = BrandtModule(p)

dim = B.dimension()
print("Brandt module dimension (= # supersingular curves at p=%d): %d" % (p, dim))
assert dim == 15, "Expected 15 supersingular curves at level 167, got %d" % dim

# The Eichler-Deuring mass formula: h_ss(p) = floor(p/12) + epsilon(p mod 12).
# For 167 = 11 mod 12, epsilon = 2 (both j=0 and j=1728 supersingular).
eichler_deuring = (p // 12) + 2
print("Eichler-Deuring floor(167/12) + 2 = %d + 2 = %d" % (p // 12, eichler_deuring))
assert eichler_deuring == 15
assert p % 12 == 11, "167 must be 11 mod 12 (crystallographic restriction)"

# --- The Brandt matrix B_2(167) = the T_2 Hecke operator -------------------
B2 = B.hecke_matrix(2)
print("\nB_2(167) is a %d x %d integer matrix." % (B2.nrows(), B2.ncols()))
assert B2.nrows() == 15 and B2.ncols() == 15

# --- Verify 3-regularity (each vertex has q+1 = 3 two-isogeny neighbours) ---
# The Brandt matrix is (q+1)-regular: every column sums to q+1 = 3. This is
# the statement that each supersingular curve has exactly three 2-isogeny
# neighbours (counted with Brandt multiplicity). The constant vector is then
# an eigenvector with eigenvalue 3 -- the PHOTON eigenvalue (Chapter 5 §5.3.2).
col_sums = [sum(B2.column(j)) for j in range(B2.ncols())]
print("Column sums (should all be 3): %s" % col_sums)
assert all(s == 3 for s in col_sums), "B_2(167) is not 3-regular!"
print("  -> B_2(167) is 3-regular (q+1 = 3). Photon eigenvalue lambda = 3 confirmed.")

# --- The Eisenstein (photon) eigenvalue ------------------------------------
# The constant vector (1,1,...,1) is an eigenvector with eigenvalue 3.
ones = vector([1] * 15)
image = B2 * ones
print("\nB_2 * (1,1,...,1) = %s" % list(image))
assert image == 3 * ones, "Constant vector is not a 3-eigenvector!"
print("  -> Eisenstein/photon mode: constant vector has eigenvalue exactly 3.")

# --- Brandt trace sigma_1 = Tr(B_2(167)) -----------------------------------
# sigma_1 = 4 is the framework's Brandt trace = self-flip count at the four
# enhanced-Aut cells (j=0 and j=1728 and conjugates). It enters the det A
# forcing as sigma_1^2 = 16 (det A = -|2O|*sigma_1^2 = -48*16 = -768) and the
# Bekenstein 1/4 = 1/sigma_1 reading.
# Lean: lean/Framework/Brandt/WalkCountVector.lean (sigma1 = 4);
#       lean/Framework/Alpha/DetAForced.lean (sigmaOneSquared = 16);
#       lean/Framework/Alpha/BekensteinAtVacuum.lean (1/4 = 1/sigma_1).
sigma1 = B2.trace()
print("\nBrandt trace sigma_1 = Tr(B_2(167)) = %d" % sigma1)
assert sigma1 == 4, "Expected sigma_1 = 4, got %d" % sigma1
print("  -> sigma_1 = 4 (Brandt trace = enhanced-Aut self-flip count).")

# --- Walk-count traces sigma_k = Tr(B_2(167)^k) ----------------------------
# The framework's walk-count vocabulary: sigma_k = Tr(B_2^k). These feed every
# mass backbone (Chapter 7): proton uses sigma_3 = 34, pion uses sigma_4 = 278,
# Z uses sigma_2 = 50. Lean: lean/Framework/Brandt/WalkCountVector.lean.
print("\nWalk-count traces sigma_k = Tr(B_2(167)^k):")
Bk = identity_matrix(15)
sigmas = []
for k in range(1, 7):
    Bk = Bk * B2
    sk = Bk.trace()
    sigmas.append(sk)
    print("  sigma_%d = %d" % (k, sk))
# Cross-check the framework's load-bearing trace values.
assert sigmas[0] == 4,   "sigma_1 should be 4"
assert sigmas[1] == 50,  "sigma_2 should be 50 (Z-boson backbone + alpha_EM = 1/sqrt(50))"
assert sigmas[2] == 34,  "sigma_3 should be 34 (proton backbone 1836 = 34*54)"
assert sigmas[3] == 278, "sigma_4 should be 278 (pion backbone 273 = 278 - 5)"
print("  -> sigma_2 = 50, sigma_3 = 34, sigma_4 = 278 confirmed (mass backbone factors).")

print("\n=============================================================")
print("B_2(167) constructed and verified:")
print("  15x15 integer matrix, 3-regular, photon eigenvalue 3,")
print("  Brandt trace sigma_1 = 4, walk counts [4, 50, 34, 278, ...].")
print("  This is the framework's Hamiltonian-bearing operator.")
print("=============================================================")
