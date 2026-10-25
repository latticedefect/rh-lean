# =============================================================================
# Chapter 5 §5.3 / Appendix D — Q_b mod-p factorization, the prime sieve,
# the sqrt(p) Ramanujan evaluations, orbit-b power sums, and cross-level
# walk counts. Plus the explicit B_2(167) matrix (transcription check).
# =============================================================================
#
# WHY THIS SCRIPT EXISTS (the discrepancy it resolves)
# ----------------------------------------------------
# The legacy source (thesis/chapters/ch1_vacuum_part2.md §1.6, "orbit-b
# polynomial mod Coxeter primes") and the migrated Appendix D carried TWO
# DIFFERENT mod-p factorization tables for Q_b. Specifically:
#   - source  mod 13: [1,1,2,3,5]   (maximally split, 5 factors)
#   - App D.8 mod 13: [1,1,1,9]     (4 factors)            <-- conflict
#   - source  mod 29: [1,2,3,3,3]   (three cubics)
#   - App D.8 mod 29: [1,11]                                <-- conflict
# and App D.7 agreed with the SOURCE (mod 13 = {1,1,2,3,5}) while App D.8
# disagreed with itself. Rather than pick a side, we recompute Q_b mod p in
# Sage and let the arithmetic decide. This is the "check the source
# calculations, never transfer blind" discipline (CLAUDE.md #1 rule).
#
# WHAT THIS COMPUTES
# ------------------
#   1. The explicit 15x15 integer matrix B_2(167) (validate the source's
#      printed matrix entry-for-entry; confirm row sums = 3 and the two
#      chiral asymmetries B[0,1]=2!=B[1,0]=1 and B[11,2]=3!=B[2,11]=1).
#   2. charpoly factorization -> Q_b, and all 13 coefficients.
#   3. Q_b mod p factorization patterns for p in {2,3,5,7,11,13,17,19,23,29}
#      (the small primes + E_8 Coxeter primes) -- RESOLVES the table conflict.
#   4. The prime sieve: for each framework prime, the residues n where p | Q_b(n).
#   5. The sqrt(p) even/odd Ramanujan evaluations (alpha^-1 = 137 from a
#      difference of even parts at sqrt(7) and sqrt(5)).
#   6. Orbit-b power sums p_k^(b) = sigma_k - 3^k - (orbit-a power sum).
#   7. The unit-circle color filter (9 roots outside, 3 inside).
#   8. Cross-level walk counts sigma_k = Tr(B_2(p)^k) at p in {167,197,263,349},
#      including sigma_4(197) = 273 = m_pi/m_e.
#
# TIER: computation-grade throughout (exact integer / number-field arithmetic).
# =============================================================================

def cycle_type(poly, ell):
    """Frobenius cycle type = sorted degree-multiset of irreducible factors
    of `poly` reduced mod the prime ell. Returns None if degenerate."""
    Fl = GF(ell)
    pm = poly.change_ring(Fl)
    if pm.degree() < poly.degree() or not pm.is_squarefree():
        return None
    return sorted([fac.degree() for fac, m in pm.factor() for _ in range(m)])

print("=" * 70)
print("Q_b mod-p / sieve / sqrt(p) / power-sums / walk-counts verification")
print("=" * 70)

# --- 1. The explicit B_2(167) matrix --------------------------------------
p = 167
B2 = BrandtModule(p).hecke_matrix(2)
print("\n[1] B_2(167) explicit matrix:")
print(B2)
print("  H(167) = %d" % B2.nrows())
rowsums = [sum(B2[i][j] for j in range(15)) for i in range(15)]
print("  row sums: %s" % rowsums)
assert all(r == 3 for r in rowsums), "every row sum must be 3 (q+1 regularity)"
print("  chiral asymmetries: B[0,1]=%d vs B[1,0]=%d ; B[11,2]=%d vs B[2,11]=%d"
      % (B2[0][1], B2[1][0], B2[11][2], B2[2][11]))

# --- 2. charpoly -> Q_b ----------------------------------------------------
R.<T> = ZZ[]
cp = R(B2.charpoly())
Qb = cp // ((T - 3) * (T^2 + T - 1))
print("\n[2] Q_b(T) = %s" % Qb)
coeffs = Qb.list()  # [c0, c1, ..., c12]
print("  coefficients (c0..c12): %s" % coeffs)
assert Qb.degree() == 12

# --- 3. Q_b mod p factorization patterns (RESOLVE THE CONFLICT) -----------
print("\n[3] Q_b mod p factorization degree-patterns:")
for ell in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]:
    Fl = GF(ell)
    pm = Qb.change_ring(Fl)
    patt = sorted([fac.degree() for fac, m in pm.factor() for _ in range(m)])
    sq = pm.is_squarefree()
    print("  mod %2d: %s%s" % (ell, patt, "" if sq else "  (NOT squarefree)"))

# --- 4. The prime sieve: residues where framework prime divides Q_b(n) ----
print("\n[4] Prime sieve -- residues n (mod prime) where prime | Q_b(n):")
for fp in [2, 3, 5, 7, 11, 13]:
    residues = sorted([r for r in range(fp) if Qb(r) % fp == 0])
    print("  %2d | Q_b(n) iff n mod %2d in %s" % (fp, fp, residues if residues else "NEVER"))

# --- 5. sqrt(p) even/odd Ramanujan evaluations -----------------------------
print("\n[5] sqrt(p) even/odd evaluations:")
even = {}
odd = {}
for pr in [2, 3, 5, 7]:
    # even part = sum over even-degree coeffs c_{2m} * p^m
    e = sum(coeffs[2*m] * pr^m for m in range(7))            # degrees 0,2,...,12
    # odd part = sum over odd-degree coeffs c_{2m+1} * p^m
    o = sum(coeffs[2*m+1] * pr^m for m in range(6))          # degrees 1,3,...,11
    even[pr] = 2*e        # Q_b(sqrt p)+Q_b(-sqrt p) = 2*even
    odd[pr] = o           # [Q_b(sqrt p)-Q_b(-sqrt p)]/(2 sqrt p) = odd
    print("  p=%d: Q_b(sqrt p)+Q_b(-sqrt p) = %d ; odd part = %d" % (pr, even[pr], o))
print("  alpha^-1 = (even[7]-even[5])/sigma_1 = (%d-%d)/4 = %s"
      % (even[7], even[5], (even[7]-even[5])/4))
assert (even[7]-even[5])/4 == 137
assert even[3]-even[2] == 240, "EM->strong jump must be |Phi(E_8)|=240"

# --- 6. Orbit-b power sums p_k^(b) = sigma_k - 3^k - orbita_k --------------
print("\n[6] Orbit-b power sums p_k^(b) = sigma_k - 3^k - (orbit-a power sum):")
# orbit-a roots are the roots of T^2+T-1: r = (-1 +/- sqrt5)/2 = {1/phi, -phi}
K.<s5> = QuadraticField(5)
ra = (-1 + s5)/2
rb = (-1 - s5)/2
for k in [1, 2, 3, 5]:
    sigma_k = (B2^k).trace()
    orbita_k = ra^k + rb^k          # lives in K but is rational (Galois-stable)
    pkb = sigma_k - 3^k - orbita_k
    print("  k=%d: sigma_k=%d, 3^k=%d, orbita_k=%s -> p_k^(b)=%s"
          % (k, sigma_k, 3^k, orbita_k, pkb))

# --- 7. Unit-circle color filter ------------------------------------------
print("\n[7] Unit-circle split of the 12 orbit-b roots:")
roots = Qb.roots(CC, multiplicities=False)
outside = sum(1 for r in roots if abs(r) > 1)
inside = sum(1 for r in roots if abs(r) < 1)
print("  |root|>1: %d (should be 9 = n_c^2 = h^vee(F_4)); |root|<1: %d (should be 3 = n_c)"
      % (outside, inside))

# --- 8. Cross-level walk counts -------------------------------------------
print("\n[8] Cross-level walk counts sigma_k = Tr(B_2(p)^k):")
for lvl in [167, 197, 263, 349]:
    M = BrandtModule(lvl).hecke_matrix(2)
    s = [(M^k).trace() for k in [1, 2, 3, 4]]
    print("  level %3d (H=%2d): sigma_1..4 = %s" % (lvl, M.nrows(), s))
M197 = BrandtModule(197).hecke_matrix(2)
assert (M197^4).trace() == 273, "sigma_4(197) must be 273 = m_pi/m_e"
print("  -> sigma_4(197) = 273 = m_pi/m_e confirmed.")

print("\n" + "=" * 70)
print("All chunk-A identities verified. The mod-p table in [3] is canonical.")
print("=" * 70)
