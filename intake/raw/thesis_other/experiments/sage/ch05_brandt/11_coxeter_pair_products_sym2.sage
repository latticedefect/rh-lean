# =============================================================================
# Chapter 5 §5.4 — two more E_197 ↔ E_8 theorems: the Coxeter pair products
# (Thm 1) and the Sym^2-at-Coxeter-primes table (Thm 5).
# =============================================================================
#
# Companion to 10_E197_curve_selection.sage (which establishes Thm 3 FCC
# uniqueness, Thm 4 level selection, and the Euler mass/mixing split Thm 2).
# Here we record the remaining two of the "six theorems" of the old-thesis
# §5.3 that connect the electron curve E_197 to the E_8 Coxeter structure.
# (Thm 6, the Monster relation, lives in Chapter 13 §13.1.4.)
#
# The single input is the Frobenius trace a_p = p + 1 - #E_197(F_p) of the
# electron curve E_197 = 197a1 (y^2 + y = x^3 - 5x + 4). Every downstream
# integer below is a framework constant.
#
# TIER: computation-grade (exact, against the curve). The framework-constant
#       identifications are identification-grade (read in the prose).
#
# CROSS-CHECK: independently reproduces the framework's own receipts —
#   fresh_derivation/50_hy_bridge/49_T3_orbit_a_sym2.sage (the Sym² a_p²−p table with
#   the framework-constant classification, incl. 47=L_8) and
#   fresh_derivation/05_census/ch1_1_5_frobenius_traces_coxeter.md /
#   30_elliptic_curve_197/04_frobenius_traces (the a_p of E_197; a_59=0 a GENUINE
#   supersingular hit, #E(F_59)=60=S·Z_A). Independent agreement, not a re-run.
# =============================================================================

E = EllipticCurve([0, 0, 1, -5, 4])   # E_197 = 197a1
assert E.conductor() == 197

primes10 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]    # the first 10 primes
a = {p: E.ap(p) for p in primes10}
print("E_197 Frobenius traces a_p:", a)
# resolved signs: {2:-2, 3:0, 5:0, 7:-3, 11:4, 13:-2, 17:-8, 19:-3, 23:-3, 29:7}
assert a == {2: -2, 3: 0, 5: 0, 7: -3, 11: 4,
             13: -2, 17: -8, 19: -3, 23: -3, 29: 7}

# -----------------------------------------------------------------------------
# Thm 5 — Sym^2 at the Coxeter primes.  a_p^2 - p (the symmetric-square
# Frobenius eigenvalue) at the first 10 primes is a framework constant for
# every prime (10/10):
# -----------------------------------------------------------------------------
sym2 = [a[p] * a[p] - p for p in primes10]
print("\n[Thm 5] Sym^2  a_p^2 - p :", sym2)
assert sym2 == [2, -3, -5, 2, 5, -9, 47, -10, -14, 20]
# identifications: {σ_1^(b), -n_c, -S, σ_1^(b), S, -n_c^2, L_8, -2S, -dim G_2, NB_2}
#   a_17^2 - 17 = 47 = L_8  (Z-boson factor, Monster prime); a_29^2-29 = 20 = σ_1·S = NB_2.

# -----------------------------------------------------------------------------
# Thm 1 — Coxeter pair products.  The 8 E_8 Coxeter exponents
# {1,7,11,13,17,19,23,29} pair under the Coxeter number h = 30 as
# (1,29),(7,23),(11,19),(13,17).  The product of E_197 Frobenius traces over
# each pair (with the unit exponent 1 carrying the trivial/Eisenstein trace 1):
# -----------------------------------------------------------------------------
def trace_at(m):                 # exponent 1 -> trivial trace 1; else a_m
    return 1 if m == 1 else a[m]
pairs = [(1, 29), (7, 23), (11, 19), (13, 17)]
prods = [trace_at(i) * trace_at(j) for (i, j) in pairs]
print("\n[Thm 1] Coxeter pair products:", prods)
assert prods == [7, 9, -12, 16]          # = {b, h^v(F_4), -Z_A, 2^σ_1}

# elementary symmetric functions of the three non-trivial products {9,-12,16}:
three = [9, -12, 16]
e1 = three[0] + three[1] + three[2]
e2 = three[0]*three[1] + three[0]*three[2] + three[1]*three[2]
e3 = three[0] * three[1] * three[2]
print("  e1,e2,e3 =", e1, e2, e3)
assert e1 == 13                          # N_+
assert e2 == -156 and -e2 == E.Np(167)   # -#E_197(F_167) = -156 = -(Z_A·N_+)
assert e3 == -1728                        # -Z_A^3 = -j(Z[i])  (the i-CM j-invariant)

# pairwise differences of {9,-12,16} are all of the form {1, n_c, σ_1}·b:
diffs = [three[0]-three[1], three[0]-three[2], three[1]-three[2]]
print("  pairwise diffs =", diffs)
assert diffs == [21, -7, -28]            # {n_c·b, -b, -σ_1·b} = {3,-1,-4}·7

# -----------------------------------------------------------------------------
# The Monster triple {47, 59, 71} of E_197 (old-thesis §5.5; the Co-59 nuclear
# anchor of Chapter 9 §9.3.6). 196883 = 47·59·71 is the Monster's first irrep.
# -----------------------------------------------------------------------------
mt = {p: E.ap(p) for p in [47, 59, 71]}
print("\n[Monster triple {47,59,71}] a_p =", mt)
assert E.Np(59) == 60 and mt[59] == 0    # #E_197(F_59)=60=|A_5|=S·Z_A; a_59=0 (supersingular)
assert mt[71] * mt[71] - 71 == -7        # Sym^2 at 71 = -7 = -b (closes the Sym^2 pattern)
print("  #E_197(F_59) = 60 = |A_5| (a_59 = 0, supersingular); a_71^2 - 71 = -7 = -b")

# -----------------------------------------------------------------------------
# Thm 3 uniqueness (re-verified honestly): E_197 is the UNIQUE isogeny class of
# prime conductor < 500 meeting the four FCC point counts.  #E(F_p) = p+1-a_p is
# isogeny-invariant, so scanning one optimal curve per class is decisive.
# (Old §5.3 claimed "1 of 185 curves, p=0.005"; the actual Cremona count of curves
#  of prime conductor < 500 is 58, not 185 — corrected. Uniqueness stands.)
# -----------------------------------------------------------------------------
fcc = {2: 5, 3: 4, 5: 6, 7: 11}
n_classes = 0
matches = []
for N in prime_range(11, 500):
    for Ec in cremona_optimal_curves([N]):
        n_classes += 1
        if all(Ec.Np(p) == v for p, v in fcc.items()):
            matches.append(Ec.label())
print("\n[Thm 3 uniqueness] prime-conductor isogeny classes < 500 scanned:", n_classes)
print("  classes meeting the four FCC point counts:", matches)
assert matches == ['197a1']
print("  total curves (all classes) of prime conductor < 500 =",
      sum(CremonaDatabase().number_of_curves(N) for N in prime_range(11, 500)))

print("\nAll Thm 1 + Thm 5 + Monster-triple + uniqueness identities verified against E_197 = 197a1.")
