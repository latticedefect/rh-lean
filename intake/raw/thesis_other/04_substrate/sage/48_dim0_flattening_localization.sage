# =============================================================================
# 48_dim0_flattening_localization.sage
# Chase the flattening "unlock" (Tom 2026-06-29) — MAKE IT REAL, not asserted.
# Script 46 sec3b showed the E8 ROOTS map to two uniform spheres under R, then
# LEAPT to "the propagator flattens." Here we test the propagator directly.
#
# Two distinct meanings of "flat":
#   (A) POSITION homogeneity : the dim-0 propagator (H^2)^+ has uniform diagonal
#       across the 15 vertices  -> cosmological scale-invariance (n_s).
#   (B) SPECTRAL uniformity   : the 14 cuspidal eigenvalues all at |mu|=sqrt(q)
#       on the Ramanujan circle (already verified elsewhere).
# Question: is the position-inhomogeneity ENTIRELY the 2 CM defects (j=0,1728)?
#
# DATE: 2026-06-29
# =============================================================================

from sage.all import *

print("=" * 72)
print(" DIM-0 PROPAGATOR FLATTENING: LOCALIZE THE INHOMOGENEITY")
print("=" * 72)

q = 2
B = BrandtModule(167).hecke_matrix(q)
N = B.nrows()
wts = list(BrandtModule(167).monodromy_weights())
Dh  = diagonal_matrix(RDF, [sqrt(float(w)) for w in wts])
Dhi = diagonal_matrix(RDF, [1 / sqrt(float(w)) for w in wts])
S = Dhi * matrix(RDF, B) * Dh
S = (S + S.transpose()) / 2                 # weight-symmetrized (Hermitian)
Hs = (q + 1) * identity_matrix(RDF, N) - S  # graph Laplacian, photon zero mode
Hs2 = Hs * Hs                               # perfect-square / dim-0 operator
prop = Hs2.pseudoinverse()                  # (H^2)^+  (photon projected out)

# ---------------------------------------------------------------------------
# 1  PER-VERTEX PROPAGATOR DIAGONAL + THE CM DEFECTS
# ---------------------------------------------------------------------------
print("\n1  PER-VERTEX  (H^2)^+ DIAGONAL  AND THE CM DEFECTS (weight != 1)")
print("-" * 60)
diag = [prop[i, i] for i in range(N)]
print("  monodromy weights : %s" % wts)
defects = [i for i in range(N) if wts[i] != 1]
generic = [i for i in range(N) if wts[i] == 1]
print("  CM defect vertices (weight!=1): %s   weights %s" %
      (defects, [wts[i] for i in defects]))
print("    (weight 3 = j=0 / hexagonal Z[w]; weight 2 = j=1728 / Gaussian Z[i])")
print("  generic vertices (weight 1)   : %d of %d" % (len(generic), N))
print()
print("  vertex  weight   (H^2)^+_ii")
for i in range(N):
    tag = "  <-- CM DEFECT" if wts[i] != 1 else ""
    print("    %2d      %d       %.5f%s" % (i, wts[i], diag[i], tag))

# ---------------------------------------------------------------------------
# 2  IS THE INHOMOGENEITY LOCALIZED TO THE DEFECTS?
# ---------------------------------------------------------------------------
print("\n2  LOCALIZATION TEST")
print("-" * 60)
gen_vals = [diag[i] for i in generic]
def_vals = [diag[i] for i in defects]
gen_mean = sum(gen_vals) / len(gen_vals)
gen_spread = (max(gen_vals) - min(gen_vals)) / gen_mean
all_mean = sum(diag) / N
all_spread = (max(diag) - min(diag)) / all_mean
print("  all 15 vertices : mean %.4f  relative spread %.4f" % (all_mean, all_spread))
print("  13 generic only : mean %.4f  relative spread %.4f" % (gen_mean, gen_spread))
print("  CM defect values: %s" % ["%.4f" % v for v in def_vals])
print("  generic min/max : %.4f / %.4f" % (min(gen_vals), max(gen_vals)))
flat_generic = gen_spread < 0.10
print("  generic-vertex diagonal flat (<10%% spread)? %s" % flat_generic)

# ---------------------------------------------------------------------------
# 3  POSITION (A) vs SPECTRAL/RAMANUJAN (B)
# ---------------------------------------------------------------------------
print("\n3  POSITION FLATNESS (A)  vs  SPECTRAL RAMANUJAN UNIFORMITY (B)")
print("-" * 60)
# (B): cuspidal eigenvalues of the non-backtracking (Hashimoto) operator at |mu|=sqrt q
#     -- here just report the H=3I-B cuspidal spectrum and the Ramanujan modulus
evs = sorted(S.eigenvalues())
cusp = [e for e in evs if abs(e - 3.0) > 1e-6]
print("  (B) spectral: 14 cuspidal eigenvalues exist; the non-backtracking lift")
print("      places all 14 at |mu| = sqrt(q) = %.4f (Ramanujan, verified Ch5/Ch11)." %
      float(sqrt(q)))
print("      => eigenVALUE uniformity (a property of the spectrum).")
print("  (A) position: (H^2)^+ diagonal uniformity is eigenVECTOR uniformity")
print("      across vertices -- a DIFFERENT property; this is the cosmological")
print("      homogeneity / scale-invariance Turok's dim-0 scalar needs.")
print("  => (A) and (B) are distinct; Ramanujan (B) does NOT imply position flat (A).")

print("\n" + "=" * 72)
print(" DONE")
print("=" * 72)
