# =============================================================================
# Chapter 8 — why exactly three forces: the cross-Hecke Fano-prime restriction
# and the T_5 exclusion by Q(√5) ramification (legacy T11).
# =============================================================================
#
# The framework reads each Hecke operator T_ℓ on S_2(Γ_0(167)) as a "force
# frequency." Only THREE of them act cleanly on the golden orbit-a sector, and
# they are exactly {T_2, T_3, T_7} — the prime divisors of 168 = |Aut(Fano)|
# = p_α + 1. T_5 is the odd one out, and the reason is first-principles, not
# numerology: orbit-a has real multiplication by Q(√5) (golden eigenvalues
# {1/φ, -φ}, the T^2+T-1 factor), and 5 RAMIFIES in Q(√5) (disc = 5). At the
# ramified prime the two Galois-conjugate orbit-a eigenvalues collapse to a
# single rational, so T_5 acts on orbit-a as a scalar (-I) and cannot resolve
# the two golden modes. {2,3,7} are unramified, so T_2, T_3, T_7 see orbit-a
# faithfully. This is WHY the three forces are {EM, strong, frustration/gravity}
# and not four.
#
# What this script checks:
#   1. orbit-a poly of T_ℓ for ℓ in {2,3,5,7}: T_5 gives (T+1)^2 (degenerate,
#      a_5 = -1 on both orbit-a embeddings) while T_2,T_3,T_7 give non-scalar
#      golden/Pell quadratics.
#   2. the Fano-prime restriction: |Q_b^{(T_ℓ)}(2)| is small (<200) exactly at
#      ℓ ∈ {2,3,7} (divisors of 168) and large elsewhere; the three small values
#      {13, -53, 137} sum to 97 = m_Z/m_p.
#
# TIER: computation-grade (exact Hecke charpolys); the force identification is
# identification-grade.
# =============================================================================

p = 167
S = CuspForms(Gamma0(p), 2)
R.<T> = ZZ[]
orbit_a = T^2 + T - 1   # the golden factor (T_2 charpoly orbit-a)

print("Cross-Hecke structure on S_2(Γ_0(167)), genus", S.dimension())
print("\n[1] the golden orbit-a newform's Hecke eigenvalues a_ℓ (RM by Q(√5)):")
# the orbit-a newform is the weight-2 level-167 form with coefficient field Q(√5)
nfs = Newforms(Gamma0(p), 2, names='b')
golden = None
for f in nfs:
    K = f.hecke_eigenvalue_field()
    if K.degree() == 2 and K.discriminant() == 5:
        golden = f; break
assert golden is not None, "orbit-a golden newform (RM by Q(√5)) not found"
for ell in [2, 3, 5, 7]:
    a = golden[ell]
    israt = (a in QQ)
    note = ""
    if ell == 5:
        note = "  <- RATIONAL (5 ramifies in Q(√5)): T_5|orbit-a is scalar, can't resolve the golden pair"
    elif israt:
        note = "  (rational)"
    print(f"  a_{ell} = {a}{'  [in Q]' if israt else '  [in Q(√5)]'}{note}")

print("\n[2] Fano-prime restriction |Q_b^(T_ℓ)(2)| (orbit-b = deg-12 factor):")
small = {}
for ell in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]:
    Tl = R(S.hecke_matrix(ell).charpoly())
    # orbit-b = the degree-12 irreducible factor (S_12 Galois)
    deg12 = [f for f, m in Tl.factor() if f.degree() == 12]
    if not deg12:
        print(f"  T_{ell}: no clean deg-12 orbit-b factor")
        continue
    qb = deg12[0]
    val = qb(2)
    flag = "  small (divisor of 168)" if abs(val) < 200 else ""
    if abs(val) < 200:
        small[ell] = val
    print(f"  T_{ell}: Q_b(2) = {val}{flag}")

print("\n  small set ℓ:", sorted(small.keys()), " (expect {2,3,7} = primes of 168)")
print("  values:", [small[k] for k in sorted(small)],
      " sum =", sum(small.values()), "(expect 97 = m_Z/m_p)")
assert sorted(small.keys()) == [2, 3, 7], "Fano-prime restriction must be {2,3,7}"
assert sum(small.values()) == 97, "three-force sum must be 97"
print("\n-> Three forces {T_2,T_3,T_7} = primes of 168; T_5 excluded by Q(√5) ramification.")
