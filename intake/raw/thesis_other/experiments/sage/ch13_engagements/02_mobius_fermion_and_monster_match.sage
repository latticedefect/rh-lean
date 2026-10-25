# =============================================================================
# Chapter 13 §13.1.4 + §13.6.5 — The primon-gas fermion operator (Möbius) and
# the honest framework-vs-Monster prime match.
# =============================================================================
#
# WHY THIS RECEIPT EXISTS (the narrative role, not just the numbers)
# -----------------------------------------------------------------
# Chapter 4 reads energy as a bit flip on an E8 root vector; §1.2's "What energy
# IS" closes that into statistical mechanics, and the rigorous backbone is the
# Erdős-Kac theorem (the number of distinct prime factors ω(n) is asymptotically
# Gaussian — Boltzmann/Gaussian emerging from primon statistics IS a theorem,
# Erdős-Kac 1940). The SAME primon-gas picture supplies the fermion operator:
# the Wikipedia primon gas gives (-1)^F = μ(n), the Möbius function. This script
# verifies two honest claims that sit at the heart of Chapter 13's assessment.
#
# CLAIM 1 (§13.6.5) — the Möbius/fermion classification of the framework
#   vocabulary, INCLUDING where the simple "matter=fermion / vacuum=forbidden /
#   mixing=boson" hypothesis SUCCEEDS and where it FAILS. The honest result:
#     * ALL framework-named PRIMES are Möbius-fermions (μ=-1), 100%. This is the
#       same fermion operator that the Atkin-Lehner U_167 involution realises on
#       the Brandt eigenmodes (Chapter 11 §11.5.2): one operator, two levels
#       (integers via μ(n); modular forms via U_p).
#     * μ(144)=0 (144 = 2^4·3^2 is NOT squarefree) — Pauli-blocked. This FORCES
#       the bridge number NB_6 = 144 = Z_A^2 to be used ONLY as a collective
#       4th-moment ensemble average (1/N)Σ(α·β)^4 over the 240 E8 root pairs,
#       never as a single-particle trace. The arithmetic forces the reading.
#     * the "mixing → boson" axis FAILS (≈1/3), and at extended scale the
#       aggregate F/×/B distribution is statistically generic (matches the
#       6/π² squarefree density). So the Möbius SIGNATURE lives in specific
#       sub-families (the primes), NOT in aggregate counting — another
#       anti-"vocabulary-density" honest catch.
#
# CLAIM 2 (§13.1.4) — the framework-vs-Monster prime match is a SEPARATE, weaker
#   claim than the Monster's own +4.64σ Erdős-Kac prime-richness (that lives in
#   07_erdos_kac_prime_richness.sage). Against an 85%-small-prime-density null
#   the framework's containment of all 15 Ogg primes is only a ~1.6σ excess —
#   real structural bias (a 2.5× hit-rate ratio, 100% on Monster vs 40% on
#   non-Monster ≤71, driven by including 59 and 71) but modest in magnitude.
#
# TIER: computation-grade (exact μ on integers; exact contingency counts).
# =============================================================================

print("="*78)
print("CLAIM 1 — Möbius/fermion classification of the framework vocabulary")
print("="*78)

# The framework vocabulary, value -> (name, physical category).
# Categories: 'matter' (level primes, matter selectors, alpha^-1, class numbers),
#             'vacuum' (coordination, dimension, group order, prime power),
#             'mixing' (interface, cosmology, photon cell count).
vocab = {
    2:("sigma_1^(b) orbit-b trace","matter"), 3:("n_c color","matter"),
    4:("sigma_1 Brandt trace","vacuum"),      5:("S coplanar","matter"),
    6:("Z_B interface","mixing"),             7:("b frustration","matter"),
    8:("rank(E_8)","vacuum"),                 9:("h(F_4)^v","vacuum"),
    10:("mod_deg(E_197)","mixing"),           11:("beta_0 / muon backbone","matter"),
    12:("Z_A kissing","vacuum"),              13:("N_+ AL bosonic","matter"),
    14:("dim(G_2)","vacuum"),                 15:("H(167) class number","vacuum"),
    16:("sigma_1^2 = P_3","vacuum"),          17:("H(197)=m_5 electron class","matter"),
    18:("h(E_7)","vacuum"),                   19:("m_6 / Omega_Lam denom","matter"),
    20:("sigma_1 S","vacuum"),                21:("n_c b","mixing"),
    23:("H(263)=m_7 muon class","matter"),    24:("|2T|; dim SU(5)","vacuum"),
    28:("sigma_1 b; dim SO(8)","vacuum"),     29:("H(349)=m_8 tau class","matter"),
    30:("h(E_8)","vacuum"),                   31:("Mersenne M_4","matter"),
    32:("2^S","vacuum"),                      34:("sigma_3(167) walk count","mixing"),
    37:("Z_B^2+1","matter"),                  38:("sigma_2^(b) power sum","mixing"),
    40:("P_4 = S*rank","vacuum"),             41:("sigma_1^2+S^2","matter"),
    42:("P_5 = b*Z_B","matter"),              45:("dim SO(10)","vacuum"),
    47:("L_8 (8th Lucas); thermal","matter"), 48:("|Phi(F_4)|","vacuum"),
    50:("sigma_2(167) walk count","vacuum"),  53:("sigma_2(197) walk count","vacuum"),
    59:("Monster SS prime; Co-59","matter"),  60:("|A_5|","vacuum"),
    64:("2^Z_B","vacuum"),                    71:("alpha_s^-2 - 1; Monster","matter"),
    72:("alpha_s^-2; Z_A Z_B","vacuum"),      78:("dim(E_6)","vacuum"),
    125:("Higgs backbone","vacuum"),          126:("|Phi(E_7)|","vacuum"),
    128:("2^b spinor","vacuum"),              133:("dim(E_7)","matter"),
    137:("alpha^-1","matter"),                143:("m_3 N_+ photon cell/3","mixing"),
    144:("Z_A^2 = NB_6 = F_12 bridge","vacuum"), 167:("p_alpha vacuum level","matter"),
    168:("Fano |Aut|","vacuum"),              197:("p_e electron level","matter"),
    240:("|Phi(E_8)|","vacuum"),              256:("2^rank","vacuum"),
    263:("p_mu muon level","matter"),         273:("sigma_4(197)=m_pi/m_e","matter"),
    278:("sigma_4(167) walk count","mixing"), 349:("p_tau tau level","matter"),
    429:("photon cell count","matter"),       720:("6!","vacuum"),
    1152:("|W(F_4)|","vacuum"),               1836:("m_p/m_e","vacuum"),
}

def mob_class(n):
    m = moebius(n)
    return "F" if m == -1 else ("B" if m == 1 else "x")

ferm = [v for v in vocab if moebius(v) == -1]
forb = [v for v in vocab if moebius(v) == 0]
boso = [v for v in vocab if moebius(v) == 1]
print("\nFERMIONS (mu=-1): %d   FORBIDDEN (mu=0): %d   BOSONS (mu=+1): %d   total %d"
      % (len(ferm), len(forb), len(boso), len(vocab)))

# --- The load-bearing sub-family fact: ALL framework PRIMES are fermions ----
fw_primes = sorted([v for v in vocab if is_prime(v)])
prime_all_fermion = all(moebius(p) == -1 for p in fw_primes)
print("\nframework-named primes (%d): %s" % (len(fw_primes), fw_primes))
print("ALL framework primes are Möbius-fermions (mu=-1)? %s" % prime_all_fermion)
assert prime_all_fermion, "every prime has mu=-1 by definition; this is the 100% sub-family"

# --- The bridge number is Pauli-blocked -----------------------------------
print("\nmu(144) = %d   (144 = %s, not squarefree => Pauli-blocked)"
      % (moebius(144), str(factor(144))))
assert moebius(144) == 0
assert not is_squarefree(144)
print("  => NB_6 = 144 = Z_A^2 has NO single-particle reading; it exists only as")
print("     the collective E8 4th-moment (1/N)Σ(α·β)^4. The arithmetic forces it.")

# --- The 10 bosons: squarefree products of two distinct primes -------------
print("\nMöbius-bosons (mu=+1), factorization, and sigma_1^(b)=2 doubling:")
sig1b = 2
n_doubled = 0
for v in sorted(boso):
    fac = factor(v)
    doubled = (v % sig1b == 0) and is_prime(v // sig1b)
    n_doubled += 1 if doubled else 0
    tag = "  = sigma_1^(b)·%d" % (v // sig1b) if doubled else ""
    print("   %4d = %-12s%s" % (v, str(fac), tag))
print("  %d of %d bosons are of the form sigma_1^(b)·p (p a framework prime)"
      % (n_doubled, len(boso)))

# --- The honest catch: the AGGREGATE distribution is generic ---------------
# A naive three-class hypothesis "matter->fermion / vacuum->forbidden /
# mixing->boson" is tempting, but it is NOT robust: the assignment of an integer
# to "mixing" vs "vacuum" is a judgement call, and the legacy full scan
# (fresh_derivation/50_hy_bridge/19,55) found the mixing axis does not separate
# (a near-tie) and that, extended from 64 to 167 framework integers, the
# aggregate F/x/B split regresses to 32/46/22 — statistically indistinguishable
# from the GENERIC small-integer Möbius density. We verify that generic baseline
# directly so the honest conclusion is anchored, not asserted.
sqfree_density = float(6/pi^2)                      # asymptotic squarefree fraction
rng = range(2, 351)
gf = sum(1 for n in rng if moebius(n) == -1)
gx = sum(1 for n in rng if moebius(n) == 0)
gb = sum(1 for n in rng if moebius(n) == 1)
tot = gf + gx + gb
print("\ngeneric baseline over [2,350]:  F=%.1f%%  x=%.1f%%  B=%.1f%%   (squarefree ~ 6/pi^2 = %.1f%%)"
      % (100.0*gf/tot, 100.0*gx/tot, 100.0*gb/tot, 100.0*sqfree_density))
print("curated 64-vocab:               F=%.1f%%  x=%.1f%%  B=%.1f%%   (prime/prime-power over-sampled)"
      % (100.0*len(ferm)/64, 100.0*len(forb)/64, 100.0*len(boso)/64))
print("  -> the curated vocab looks fermion/forbidden-rich ONLY because it over-")
print("     samples primes and prime-powers; the legacy 167-integer scan regresses")
print("     to 32/46/22 ~ generic. There is NO aggregate Möbius signal. The robust")
print("     structural content is the PRIME sub-family (100% fermion) + mu(144)=0.")
# fermions and bosons are each ~half of the squarefree integers in the generic case
assert abs(gf/tot - gb/tot) < 0.05, "generic: fermions ~ bosons (both ~30%)"
assert gf/tot < 0.42 and gb/tot < 0.42, "generic split is NOT vocab's 42/42/16"

print("\n" + "="*78)
print("CLAIM 2 — framework vs Monster prime match (honest, ~1.6σ not 4.64σ)")
print("="*78)

monster = [2,3,5,7,11,13,17,19,23,29,31,41,47,59,71]   # the 15 Ogg primes
fw_le71 = sorted([p for p in fw_primes if p <= 71])
all_le71 = [p for p in primes(72)]
non_monster = [p for p in all_le71 if p not in monster]

m_and_f = [p for p in monster if p in fw_le71]
m_not_f = [p for p in monster if p not in fw_le71]
f_not_m = [p for p in fw_le71 if p not in monster]
neither = [p for p in non_monster if p not in fw_le71]

print("\nprimes <= 71: %d   Monster: %d   non-Monster: %s"
      % (len(all_le71), len(monster), non_monster))
print("2x2 contingency (primes <= 71):")
print("   Monster & framework : %d  %s" % (len(m_and_f), m_and_f))
print("   Monster \\ framework : %d  %s" % (len(m_not_f), m_not_f))
print("   framework \\ Monster : %d  %s" % (len(f_not_m), f_not_m))
print("   neither             : %d  %s" % (len(neither), neither))

hit_monster = len(m_and_f) / len(monster)
hit_non = len(f_not_m) / len(non_monster)
print("\nframework hit-rate on Monster primes:     %d/%d = %.1f%%"
      % (len(m_and_f), len(monster), 100.0*float(hit_monster)))
print("framework hit-rate on non-Monster primes: %d/%d = %.1f%%"
      % (len(f_not_m), len(non_monster), 100.0*float(hit_non)))
print("ratio (Monster / non-Monster) = %.2f" % float(hit_monster/hit_non))
assert len(m_and_f) == 15 and len(m_not_f) == 0
assert abs(float(hit_monster) - 1.0) < 1e-9 and abs(float(hit_non) - 0.4) < 1e-9

# overall framework density over all primes <= 71, and the binomial excess
dens = len([p for p in all_le71 if p in fw_le71]) / len(all_le71)   # 17/20 = 0.85
expected = float(dens) * len(monster)
excess = len(m_and_f) - expected
sd = sqrt(float(dens) * (1 - float(dens)) * len(monster))           # binomial sd
print("\noverall framework prime density <=71 = %d/%d = %.2f"
      % (len([p for p in all_le71 if p in fw_le71]), len(all_le71), float(dens)))
print("expected Monster coverage under density null = %.2f, actual = 15" % expected)
print("excess = %.2f primes = %.2f sigma  (NOT the Monster's own +4.64σ)"
      % (excess, excess/sd))
assert abs(excess - 2.25) < 0.01
assert 1.4 < excess/sd < 1.8

print("\n-> The 4.64σ is the Monster's OWN Erdős-Kac prime-richness; the framework")
print("   MATCH is ~1.6σ above the small-prime-density null. Two different numbers.")
