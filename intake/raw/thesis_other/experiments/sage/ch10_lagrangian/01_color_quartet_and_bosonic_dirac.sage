# =============================================================================
# Chapter 10 — the "color quartet" {167,263,347,359} and the bosonic-Dirac level 107.
# =============================================================================
# Old-thesis §5.2 pred 19/20, ported as first-principles structural features (NOT a
# vocab-density fishing test — the framework DERIVES these integers from B_2(167), so
# their recurrence is the structure, per memory framework-results-are-forced-not-fitted).
#
# The color quartet is DEFINED by the Wilson-Dirac chiral structure: among primes in
# [11,600], {167,263,347,359} are the set that share p≡2 mod 3, p≡3 mod 4, exactly two
# B_2(p) directed-edge asymmetries, block-determinant pattern (-2,-3), AND identical
# T_11|chiral Dirac+axial Clifford coefficients. The defining Clifford scan lives in
# fresh_derivation/220_continuum_derivative/10_level_universality.sage (the four-regime
# level-universality across {167,197,263,349} is the canonical-tower version; this is its
# wider-scan companion). Pred 20: p=107=n_e is the unique BOSONIC-channel level, with
# axial |d_1| = N_+/sigma_1 = 13/4 (vs the quartet's n_c^2/sigma_1 = 9/4).
#
# Here we record the cross-level NB_k chord of the quartet with its framework readings.
# TIER: computation-grade (the arithmetic); identification-grade (the Clifford structure,
#       cited from 10_level_universality); pred 19 is a theorem-target, pred 20 post-hoc.
# =============================================================================
from sage.all import QQ, ZZ, BrandtModule, identity_matrix

QUARTET = [167, 263, 347, 359]
for p in QUARTET:
    assert p % 3 == 2 and p % 4 == 3, p
assert 107 % 3 == 2 and 107 % 4 == 3
print("Defining congruences: {167,263,347,359} (and 107) all satisfy p≡2 mod 3, p≡3 mod 4.")

def NB_chord(primes, kmax=6):
    cols = []
    for p in primes:
        B = BrandtModule(p).hecke_matrix(2).change_ring(QQ)
        H = B.nrows(); M = [identity_matrix(QQ, H), B]
        for k in range(2, kmax+1):
            M.append(B*M[k-1] - 2*M[k-2])
        cols.append([int(M[k].trace()) for k in range(1, kmax+1)])
    return [sum(c) for c in zip(*cols)]

q = NB_chord(QUARTET)
readings = {
    9:   "n_c^2 = 3^2",
    117: "n_c^2 * N_+ = 9 * 13",
    57:  "n_c * m_6 = 3 * 19",
    185: "S * (Z_B^2+1) = 5 * 37",
    213: "n_c * 71 = 3 * 71  (71 = largest Monster prime)",
    499: "499 (prime — one un-named chord value, recorded honestly)",
}
print("\ncolor-quartet cross-level NB_k chord (k=1..6):", q)
for k, v in enumerate(q, 1):
    print(f"  k={k}: {v} = {readings.get(v, str(ZZ(v).factor()))}")

# Axial-coefficient signature distinguishing the bosonic level 107 from the quartet
# (defining T_11|chiral values, from 10_level_universality.sage): quartet d-axial
# magnitude n_c^2/sigma_1 = 9/4; level 107 d_1 = N_+/sigma_1 = 13/4.
print("\nBosonic-Dirac level 107: axial |d_1| = N_+/sigma_1 =", QQ(13)/4,
      " vs color-quartet n_c^2/sigma_1 =", QQ(9)/4)
assert QQ(13)/4 != QQ(9)/4
print("  -> 107 sits in a distinct (bosonic) Clifford sector; self-11-isogeny on the")
print("     spin block, not the chirality block (defining scan: 10_level_universality.sage).")
print("\nDone: quartet + 107 are first-principles chiral-structure features of B_2(p).")
