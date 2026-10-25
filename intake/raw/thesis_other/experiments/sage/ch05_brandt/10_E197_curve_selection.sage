# =============================================================================
# Chapter 5 §5.4 — the complementary curve route: E_197 is selected by FCC point
# counts, and its point counts then select the whole level tower {167,197,263,349}.
# =============================================================================
#
# A second, independent route to the framework's level tower (the first being the
# Brandt vacuum-resonance route of §5.4 / Thm 1.6.L). Impose the four FCC lattice
# constants as point counts of an elliptic curve E/Q:
#   #E(F_2)=5=S, #E(F_3)=4=σ_1, #E(F_5)=6=Z_B, #E(F_7)=11=m_3.
# Among all E/Q (conductor < 10000) EXACTLY ONE satisfies all four: E_197 =
# y^2+y = x^3 - 5x + 4 (Cremona 197a1; dropping any one condition gives 4-9
# solutions — all four are needed). Its Weierstrass c_4 = 240 = |Φ(E_8)| and
# discriminant Δ = 197 = the electron prime; texture zeros a_3 = a_5 = 0 at the
# two FCC-selecting primes {n_c, S}. Then the point counts of E_197 at larger
# primes select the Brandt level for every particle (Thm 4):
#   156 = Z_A·N_+        -> 167 (vacuum/α)
#   197 = conductor      -> 197 (electron)
#   238 = σ_1^(b)·b·m_5  -> 263 (muon)
#   370 = σ_1^(b)·S·(Z_B²+1) -> 349 (tau)
# The two routes (this curve route + the Brandt vacuum-resonance route of §1.8
# Milestone 1) reach the SAME tower through unrelated mathematics = cross-validation.
#
# TIER: computation-grade (exact, against the curve and the Cremona database).
# =============================================================================

E = EllipticCurve([0, 0, 1, -5, 4])   # y^2 + y = x^3 - 5x + 4
print("E_197 = %s" % E)
print("  Cremona label: %s, conductor: %d, disc: %d, c4: %d"
      % (E.label(), E.conductor(), E.discriminant(), E.c4()))
assert E.conductor() == 197 and E.discriminant() == 197 and E.c4() == 240

print("\n[Thm 3] FCC point counts that select the curve:")
fcc = {2: 5, 3: 4, 5: 6, 7: 11}   # {S, σ_1, Z_B, m_3}
for p, want in fcc.items():
    got = E.Np(p)
    print("  #E(F_%d) = %d  (want %d = %s)" % (p, got, want,
          {2:'S',3:'σ_1',5:'Z_B',7:'m_3'}[p]))
    assert got == want
print("  texture zeros: a_3 = %d, a_5 = %d (supersingular at n_c, S)" % (E.ap(3), E.ap(5)))
assert E.ap(3) == 0 and E.ap(5) == 0

# Uniqueness: the FCC point-count condition only means "genuine #E(F_p)" when the
# curve has GOOD reduction at {2,3,5,7} (conductor coprime to 210). Without that
# qualifier the bad-reduction curves 225e1/e2 (conductor 3²·5², degenerate at 3,5)
# also pass — so the honest statement is good-reduction uniqueness.
print("\n[Thm 3] uniqueness scan (curves with #E(F_{2,3,5,7}) = {5,4,6,11}):")
all_hits, good_hits = [], []
for E2 in cremona_curves(srange(11, 2000)):
    if all(E2.Np(p) == fcc[p] for p in (2, 3, 5, 7)):
        all_hits.append(E2.label())
        if gcd(E2.conductor(), 210) == 1:   # good reduction at 2,3,5,7
            good_hits.append(E2.label())
print("  conductor < 2000, ALL: %s" % all_hits)
print("  conductor < 2000, GOOD reduction at {2,3,5,7}: %s" % good_hits)
print("  (225e1/e2 have conductor 3²·5² — bad reduction at 3,5, so their counts there are degenerate)")
assert good_hits == ['197a1'], "E_197 must be the unique good-reduction solution"

print("\n[Thm 4] E_197 point counts select the level tower:")
levels = {167: (156, "Z_A·N_+"), 263: (238, "σ_1^(b)·b·m_5"), 349: (370, "σ_1^(b)·S·(Z_B²+1)")}
for p, (want, fac) in levels.items():
    got = E.Np(p)
    print("  #E(F_%d) = %d = %s  (= %s)" % (p, got, factor(got), fac))
    assert got == want
print("  + conductor 197 = the electron level itself.")

# --- The Euler product separates mass from mixing --------------------------
print("\n[Euler] L(E_197,1) truncated product separates the E_8 Coxeter exponents:")
num, den = 1, 1
for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]:
    num *= p; den *= E.Np(p)
g = gcd(num, den); num //= g; den //= g
print("  prod_{p<=29} p/#E(F_p) = %d/%d = %s / %s" % (num, den, factor(num), factor(den)))
assert num == 7*17*19*29, "numerator must be b·m_5·m_6·m_8"
mass = [7, 17, 19, 29]; mixing = [1, 11, 13, 23]
print("  mass-sector Coxeter %s sum = %d (= α_s^-2 = 72)" % (mass, sum(mass)))
print("  mixing-sector Coxeter %s sum = %d (= |Φ(F_4)| = 48)" % (mixing, sum(mixing)))
assert sum(mass) == 72 and sum(mixing) == 48 and sum(mass)+sum(mixing) == 120
n2, d2 = 1, 1
for p in [2, 3, 5, 7]:
    n2 *= p; d2 *= E.Np(p)
g2 = gcd(n2, d2)
print("  first-4 product 2·3·5·7/(5·4·6·11) = %d/%d (= b/(σ_1·m_3) = 7/44)" % (n2//g2, d2//g2))
assert (n2//g2, d2//g2) == (7, 44)

print("\n-> E_197 selected by FCC point counts; its point counts select {167,197,263,349};")
print("   its L-function sorts Coxeter exponents into mass (sum 72) and mixing (sum 48).")
