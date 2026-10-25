# =============================================================================
# 04_monster_primes_web.sage  —  the Monster primes {47, 59, 71} each tag a
#                                distinct framework sector (Chapter 13 §13.1.4)
#
# WHAT THIS VERIFIES
# ------------------
# The Monster group's first irreducible representation has dimension
#   196883 = 47 · 59 · 71
# and these three primes are the three LARGEST of the 15 supersingular/Ogg
# primes (the prime divisors of |M|). The framework's reading: each of the
# three does not merely "appear" — it tags a DISTINCT physical sector, and the
# three sectors are independent. This receipt collects and verifies the three
# taggings together (companion to 03_f4_web_footholds.sage); cross-checked in
# Wolfram (see report).
#
#   47  — THERMAL.  47 = a_17(E_197)^2 - 17  (the Sym^2 value at the electron's
#         own Coxeter exponent 17 = H(197)), and 47 = L_8 (8th Lucas number) =
#         the thermal phi-shell depth -L_8 of Ch 12 §12.1.2 (eta_B, k_B), and the
#         mirror 214 - 47 = 167 = p_alpha.  [CoxeterFrobenius.lean sym2_at_17_is_L8]
#   59  — BINDING / SUPERSINGULAR.  a_59(E_197) = 0 (59 is a supersingular prime
#         of the electron curve), so #E_197(F_59) = 60 = 5*12 = S * Z_A = |A_5|
#         (icosahedral order); 59 is the mass number of Co-59, the binding-
#         saturation anchor (Ch 9 §9.3.6).  [CoxeterFrobenius.lean e197_at_59_*]
#   71  — STRONG / COSMOLOGICAL.  71 = alpha_s^{-2} - 1  (alpha_s^2 = 1/72), the
#         largest Monster prime = the "knee" where Ogg's genus-0 primes stop
#         (Ch 13 §13.1.4); and 213 = n_c * 71 = 3*71 is the alternative
#         dark-energy depth (Ch 12 §12.3, the -1 from 214 matching McKay's
#         196884 = 196883 + 1).
#
# TIER: [computation] for every arithmetic identity below; [identification] for
#       the "each prime tags a sector" reading. HONEST BOUNDARY: this is NOT a
#       claim that the framework "is" the Monster — the Monster double-copy
#       reading is RETRACTED (registry R5); the real theorem is Ogg's genus-0
#       containment (§13.1.4). The sigma figures (Monster's own 4.64-sigma
#       prime-richness vs the framework match's ~1.6-sigma) are NOT conflated
#       here; this receipt verifies only the three exact integer taggings.
# =============================================================================

print("=" * 70)
print("  The Monster primes {47, 59, 71} — three sector taggings")
print("  (196883 = first irrep of the Monster = 47 * 59 * 71)")
print("=" * 70)

assert 47 * 59 * 71 == 196883
print(f"  47 * 59 * 71 = {47*59*71} = dim(Monster first irrep)")

E = EllipticCurve("197a1")
phi = (1 + sqrt(5)) / 2

# --- 47: THERMAL ----------------------------------------------------------
a17 = E.ap(17)
assert a17 == -8 and a17**2 - 17 == 47
L8 = lucas_number2(8, 1, -1)          # 8th Lucas number
assert L8 == 47
assert 214 - 47 == 167                # gravity depth - thermal = vacuum prime
print(f"  [47 THERMAL]  a_17(E_197) = {a17},  a_17^2 - 17 = {a17**2-17} = L_8 = {L8};"
      f"  214 - 47 = {214-47} = p_alpha")

# --- 59: BINDING / SUPERSINGULAR -----------------------------------------
a59 = E.ap(59)
N59 = 59 + 1 - a59                     # #E_197(F_59)
assert a59 == 0 and N59 == 60 == 5 * 12
print(f"  [59 BINDING]  a_59(E_197) = {a59} (supersingular);  #E_197(F_59) = {N59}"
      f" = S*Z_A = |A_5| (icosahedral);  Co-59 anchor")

# --- 71: STRONG / COSMOLOGICAL -------------------------------------------
alpha_s_sq_inv = 72                    # alpha_s = 1/sqrt(72)  =>  alpha_s^{-2} = 72
assert 71 == alpha_s_sq_inv - 1
assert 3 * 71 == 213                   # alt dark-energy depth n_c * 71
assert 213 == 214 - 1                  # the -1 = McKay 196884 = 196883 + 1
print(f"  [71 STRONG]   71 = alpha_s^-2 - 1 = {alpha_s_sq_inv}-1;  3*71 = {3*71} = 214-1"
      f"  (alt dark-energy depth; McKay 196884=196883+1)")

# --- the three are the three LARGEST Ogg/supersingular primes --------------
ogg = [2,3,5,7,11,13,17,19,23,29,31,41,47,59,71]
assert sorted(ogg)[-3:] == [47, 59, 71]
print(f"  {{47,59,71}} are the 3 largest of the 15 Ogg/supersingular primes")

print("-" * 70)
print("  THREE MONSTER PRIMES, THREE SECTORS, all integer-verified:")
print("  47 -> thermal (L_8, Sym^2@17),  59 -> binding (a_59=0, Co-59),")
print("  71 -> strong/cosmological (alpha_s^-2-1, 3*71=213).")
print("  [identification] for the tagging; the Monster-as-symmetry reading stays")
print("  RETRACTED (R5) — the theorem is Ogg genus-0 containment (§13.1.4).")
print("=" * 70)
