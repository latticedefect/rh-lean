# =============================================================================
# Chapter 12 §12.2 — The thermal φ-shell depth: 47 = L_8 completes the
# gravity(+214) / EM(+107) / electron(0) / thermal(-47) depth ladder.
# =============================================================================
#
# WHY THIS RECEIPT EXISTS (the narrative role)
# --------------------------------------------
# fresh_start/54 reframes every framework φ-exponent as a DISCRETE RG depth: one
# Banach/φ-shell step per unit, the observable's value read at the fixed point.
# Gravity sits at depth 2·n_e = 214 (the double copy, §12.2), EM at n_e = 107,
# the electron at depth 0. The THERMAL scales — Boltzmann k_B, baryon asymmetry
# η_B, the dark-matter floor, and |V_cb| — all sit at depth -L_8 = -47. The
# black holes are the Kerr primons whose flips ARE energy (Chapter 4); their IR
# conformal-primon-gas equilibrium (Hartnoll-Yang, Theorem 1.6.K) is what these
# thermal exponents measure. So 47 = L_8 is the THERMODYNAMIC keystone, and it
# is simultaneously a Monster supersingular prime — tying thermo, black-hole
# flipping, the IR, and moonshine through one integer.
#
# This script verifies, on the REAL Brandt matrix where possible (Sage owns the
# Brandt pipeline):
#   (1) 47 = L_8, the 8th Lucas number — a Galois power sum of the orbit-a pair
#       {1/φ, -φ} (the chirally-symmetric contribution at shell depth 8);
#   (2) 47 = -Q_b(1), the orbit-b matter polynomial at T=1, from the actual
#       charpoly of B_2(167) factored as (T-3)(T^2+T-1)Q_b(T);
#   (3) the mirror symmetry 214 - 47 = 167 = p_α and 214 + 47 + 1 = 262 = p_μ-1;
#   (4) the thermal/cosmological appearances (|V_cb| = 47/1152) and the Monster /
#       Sym² web identities (196883 = 47·59·71; 47 = a_17(E_197)^2 - 17);
#   (5) the falsification of the NAIVE "k_B from Erdős-Kac" reading: ln ln N = 47
#       needs N ≈ e^(e^47), astronomically unphysical, so 47 is golden (L_8),
#       NOT a prime-counting scale (consistent with §1.2's honest note).
#
# TIER: computation-grade (Lucas recurrence, exact charpoly factor, integer ids).
# =============================================================================

# --- framework integers used --------------------------------------------------
n_e   = 107         # electron gauge depth (EM at φ^-107)
Z_A   = 12          # FCC kissing number
rank  = 8           # rank(E_8)
p_a, p_e, p_mu = 167, 197, 263

# (1) 47 = L_8 via the Lucas recurrence, and the full table L_2..L_11 ----------
L = [2, 1]
for _ in range(2, 12):
    L.append(L[-1] + L[-2])
print("Lucas table L_0..L_11 =", L)
print("L_8 =", L[8], " (= 47, the thermal-scale shell depth)")
assert L[8] == 47
# the small Lucas numbers ARE framework constants (orbit-a Galois power sums):
named = {2:"L_0", 3:"n_c=L_2", 4:"sigma_1=L_3", 7:"b=L_4", 11:"beta_0=L_5",
         18:"h(E_7)=L_6", 29:"m_8=L_7", 47:"thermal=L_8", 199:"twin(p_e)=L_11"}
print("framework-named Lucas numbers:",
      {L[k]: named[L[k]] for k in range(2,12) if L[k] in named})

# (2) 47 = -Q_b(1) from the REAL Brandt matrix B_2(167) -----------------------
B = BrandtModule(167).hecke_matrix(2)
R.<T> = ZZ[]
cp = R(B.charpoly())                       # charpoly of the actual 15x15 matrix
photon  = T - 3                            # Eisenstein eigenvalue 3
orbit_a = T^2 + T - 1                      # golden pair {1/φ, -φ}
Qb, rem = cp.quo_rem(photon * orbit_a)     # orbit-b matter polynomial, deg 12
print("\ncharpoly factors cleanly as (T-3)(T^2+T-1)Q_b(T)? remainder =", rem)
assert rem == 0 and Qb.degree() == 12
print("Q_b(1) =", Qb(1), "   => -Q_b(1) =", -Qb(1), "= L_8 = 47")
assert -Qb(1) == 47
# the prime sieve {2,5} never divide Q_b at integer points ("matter can't see
# its own frustration") is a separate fact; here we only need Q_b(1) = -47.

# (3) the mirror symmetry around the electron (fresh_start/54) -----------------
grav_depth = 2 * n_e          # 214, gravity (double copy)
therm_depth = L[8]            # 47, thermal/dark
print("\nφ-shell depth ladder:  gravity +%d   EM +%d   electron 0   thermal -%d"
      % (grav_depth, n_e, therm_depth))
print("  214 - 47 = %d  (= p_α = 167, the alpha prime IS the gravity-thermal span)"
      % (grav_depth - therm_depth))
print("  214 + 47 + 1 = %d  (= p_μ - 1 = 262)" % (grav_depth + therm_depth + 1))
assert grav_depth - therm_depth == p_a == 167
assert grav_depth + therm_depth + 1 == p_mu - 1 == 262
assert 2 * n_e == 214

# (4) thermal/cosmological + Monster/Sym² web identities for 47 ----------------
Vcb_denom = Z_A^2 * rank      # 144*8 = 1152
print("\n|V_cb| = L_8 / (Z_A^2·rank) = 47/%d = %.5f  (PDG 0.0408)"
      % (Vcb_denom, float(47/Vcb_denom)))
assert Vcb_denom == 1152
assert 47 * 59 * 71 == 196883
print("196883 (Monster first irrep) = 47·59·71 ?", 47*59*71 == 196883)
E197 = EllipticCurve('197a1')
a17 = E197.ap(17)
print("a_17(E_197) =", a17, " ; a_17^2 - 17 =", a17^2 - 17, "= L_8 = 47 (Sym² at electron Coxeter)")
assert a17^2 - 17 == 47

# (5) falsify the NAIVE "k_B is ln ln N" reading ------------------------------
# ln ln N = 47  =>  N = exp(exp(47)).  Report log10(log10 N) so the scale is legible.
log10_logN = float(exp(47) * log(e, 10))   # log10(ln N) = e^47 * log10(e)
print("\nNAIVE k_B-from-Erdős-Kac test: ln ln N = 47 needs N ≈ 10^(10^%.1f)"
      % float(log(log10_logN, 10)))
print("  -> astronomically unphysical; 47 is the GOLDEN shell depth L_8, NOT a")
print("     prime-counting scale. The thermal exponent is golden, not statistical.")
print("\n-> 47 = L_8 is the thermal φ-shell depth: thermo (k_B, η_B), black-hole")
print("   flipping (Kerr-primon energy), the IR primon gas, and the Monster prime")
print("   all meet at one integer, mirror-symmetric to gravity (+214) across 167.")
