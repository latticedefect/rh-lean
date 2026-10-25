# =============================================================================
# Chapter 3 §3.4 + §3.7 — background integer claims (lattices & moonshine).
# =============================================================================
# This receipt independently verifies, in Sage, the published-mathematics integers
# that the Ch 3 background prose asserts when it sets up the framework's later use of
# the E8/Leech lattices (§3.4) and monstrous moonshine (§3.7, §3.7.4). None of these
# are framework claims — they are textbook/Annals-grade facts — but the framework
# LEANS on the specific factorizations (196560 = 240·7·9·13, 196883 = 47·59·71) and on
# the supersingular count h(167)=15, so a second engine (Sage, here; the integers are
# also attested in lean/Framework/Cascade/LeechKissing.lean, MonsterFirstIrrep.lean,
# AllFifteenOggPrimes.lean) guards against a transcription error in the prose.
#
# What is checked, with the section it backs:
#   (A) E8 has 240 roots                                  [§3.4.1, eq:elser-sloane-bg]
#   (B) Leech kissing 196560 = 240·7·9·13 (4 framework ints) [§3.4.3]
#   (C) McKay: j-coeff 196884 = 196883 + 1, 196883 = 47·59·71 (3 Ogg primes) [§3.7.2]
#   (D) Supersingular ideal-class count at p=167 is 15    [§3.3.1, §3.8.3]
#   (E) Ogg's coincidence: the 15 primes p with genus(X0(p)^+)=0 are EXACTLY the 15
#       primes dividing |Monster| (the RHS of Ogg, computed two independent ways) [§3.7.1]
#
# TIER: every assert below is computation-grade verification of a theorem-grade
# published fact. The framework's READING of these (Leech = molten gravity vacuum;
# 167 = cavity-lock level) is identification-grade and lives in Ch 4/5, not here.
# =============================================================================

print("=" * 70)
print("Ch 3 background — lattice & moonshine integers (Sage cross-check)")
print("=" * 70)

# ---------------------------------------------------------------------------
# (A) E8 root count = 240  (the base of the vacuum-digit theta expansion, §3.4.1)
# ---------------------------------------------------------------------------
E8 = RootSystem(['E', 8]).root_lattice()
n_roots = len(E8.roots())
print("\n(A) E8 roots:", n_roots)
assert n_roots == 240, n_roots
print("    240 = |Phi(E8)| confirmed (minimal vectors of norm 2).")

# ---------------------------------------------------------------------------
# (B) Leech kissing number 196560 and its framework factorization (§3.4.3)
#     196560 = 240 · 7 · 9 · 13 = |Phi(E8)| · b · 9 · 13
# ---------------------------------------------------------------------------
leech_kiss = 196560
assert 240 * 7 * 9 * 13 == leech_kiss
print("\n(B) Leech kissing number:", leech_kiss)
print("    = 240 · 7 · 9 · 13 =", 240, "·", 7, "·", 9, "·", 13,
      " (|Phi(E8)| · b · 9 · 13)")
print("    prime factorization:", factor(leech_kiss))

# ---------------------------------------------------------------------------
# (C) McKay / monstrous moonshine: the j-function q-coefficient (§3.7.2)
#     j(tau) = 1/q + 744 + 196884 q + ... ,  196884 = 196883 + 1
#     196883 = dim of the smallest non-trivial Monster irrep = 47·59·71
# ---------------------------------------------------------------------------
monster_irrep = 196883
assert 47 * 59 * 71 == monster_irrep
assert monster_irrep + 1 == 196884
# cross-check 196884 really is the q^1 coefficient of the j-function (j = E4^3/Delta):
E4 = eisenstein_series_qexp(4, 5, normalization='constant')
Delta = delta_qexp(5)
j_series = (E4^3) / Delta
c1 = j_series[1]
print("\n(C) j-function q^1 coefficient (from E4^3/Delta):", c1)
assert c1 == 196884, c1
print("    196884 = 196883 + 1  (McKay 1978)")
print("    196883 = 47 · 59 · 71 =", factor(monster_irrep), " (three Ogg primes)")

# ---------------------------------------------------------------------------
# (D) Supersingular count at p = 167 is 15 (the Brandt-module / cell dimension)
#     The framework's operator B_2(167) is 15x15 (§3.3.1, §3.8.3).
# ---------------------------------------------------------------------------
B = BrandtModule(167)
ss_count = B.dimension()
print("\n(D) Brandt module dimension at p=167 (supersingular ideal classes):", ss_count)
assert ss_count == 15, ss_count
# Eichler mass / class-number formula cross-check: floor(p/12) + epsilon
p = 167
floor_term = p // 12          # 13
# epsilon from p mod 12: for p ≡ 11 (mod 12), the two extra classes (j=0 and j=1728)
eps = {1: 1, 5: 1, 7: 1, 11: 2}[p % 12]
print("    Eichler formula floor(167/12)+eps =", floor_term, "+", eps, "=",
      floor_term + eps, " (p ≡", p % 12, "mod 12)")
assert floor_term + eps == 15
print("    h(167) = 15 confirmed two ways (BrandtModule + Eichler mass formula).")

# ---------------------------------------------------------------------------
# (E) Ogg's coincidence (§3.7.1): the 15 primes with genus(X0(p)^+) = 0 are
#     EXACTLY the 15 primes dividing the Monster order.
#     We verify the identity by:
#       (E1) listing the 15 genus-zero X0(p)^+ primes via the Fricke fixed-point
#            genus formula, and
#       (E2) factoring |Monster| and taking its prime divisors,
#     then asserting the two sets coincide.
# ---------------------------------------------------------------------------
print("\n(E) Ogg's coincidence — genus-zero X0(p)^+ primes  vs  Monster primes")

# (E2) Monster order and its prime divisors (the published group order)
monster_order = (2**46 * 3**20 * 5**9 * 7**6 * 11**2 * 13**3
                 * 17 * 19 * 23 * 29 * 31 * 41 * 47 * 59 * 71)
monster_primes = sorted(p for p, _ in factor(monster_order))
print("    Monster primes (factor |M|):", monster_primes)
assert len(monster_primes) == 15

# (E1) genus of X0(p)^+ = X0(p)/<w_p> via Riemann-Hurwitz on the degree-2 quotient.
#   2 - 2 g0 = 2(2 - 2 gplus) - nu   =>   gplus = (2 + 2 g0 - nu) / 4
#   nu = # fixed points of the Fricke involution w_p
#      = h(-4p) + (h(-p) if p ≡ 3 mod 4 else 0)     [CM discs -4p and -p]
def genus_X0plus(p):
    g0 = Gamma0(p).genus()
    if g0 == 0:
        # A degree-2 quotient of a genus-0 curve is genus 0 (the small primes
        # 2,3,5,7,13 land here; this also sidesteps their elliptic-point
        # corrections, which would otherwise break the naive Hurwitz count).
        return 0
    # Riemann-Hurwitz for the degree-2 quotient X0(p) -> X0(p)/<w_p>:
    #   2 g0 - 2 = 2(2 g+ - 2) + nu   =>   g+ = (2 + 2 g0 - nu)/4
    # nu = #fixed points of the Fricke involution w_p = h(-4p) + (h(-p) if p≡3(4)).
    h4p = pari(-4 * p).qfbclassno()
    hp = pari(-p).qfbclassno() if p % 4 == 3 else 0
    nu = Integer(h4p) + Integer(hp)
    num = 2 + 2 * g0 - nu
    assert num % 4 == 0, (p, g0, nu)   # must be an integer genus
    return num // 4

# scan a generous prime range; collect those with genus(X0(p)^+) = 0
genus_zero_plus = [q for q in prime_range(2, 100) if genus_X0plus(q) == 0]
print("    genus-zero X0(p)^+ primes (Fricke quotient):", genus_zero_plus)

assert genus_zero_plus == monster_primes, (genus_zero_plus, monster_primes)
print("    => the two sets COINCIDE — Ogg's coincidence verified.")

# control: a few non-Monster primes must have positive X0(p)^+ genus
controls = [37, 43, 67, 73, 79, 101, 103]
for q in controls:
    g = genus_X0plus(q)
    assert g > 0, (q, g)
print("    control primes", controls, "all have genus(X0^+) > 0 (non-framework).")

# framework's small-prime tower = first 7 Ogg primes (§3.7.1)
assert monster_primes[:7] == [2, 3, 5, 7, 11, 13, 17]
print("    first 7 Ogg primes =", monster_primes[:7],
      " = framework small-prime tower.")

print("\n" + "=" * 70)
print("ALL Ch 3 background integer checks passed (A–E).")
print("167 is NOT itself an Ogg/Monster prime (it is the cavity-lock LEVEL):",
      167 not in monster_primes)
print("=" * 70)
