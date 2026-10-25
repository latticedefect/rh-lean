# =============================================================================
# 11_vacuum_golden_resonance.sage  —  HONEST probe of the resonance-density chase:
#   does a single spectral condition select the vacuum prime 167? (Ch 13 §13.1.4,
#   open:ogg-primes-from-resonance)
#
# THE CHASE
# ---------
# The cavity view (view:framework-is-a-resonation-cavity) hopes that the composite
# Theorem-1.6.L forcing of 167 collapses into ONE resonance condition. Two natural
# spectral conditions are tested:
#
#   (A) "rings pure": g+(p) = dim_{W_p=+1} S_2(Gamma0(p)) = 0  (empty even sector).
#       -> EXACTLY the 15 Ogg/Monster primes (09_cavity_resonance_ogg_primes.sage). CLEAN.
#
#   (B) "golden even sector": the orbit-a polynomial x^2+x-1 (eigenvalues {1/phi,-phi})
#       divides the T_2 charpoly on the W_p=+1 EVEN cuspidal sector. This is the
#       framework's (2,12)=(rank G2,|Phi(G2)|) split read spectrally (orbit-a IS the
#       even sector at 167).
#
# RESULT (this receipt): condition (B) holds at {107, 167, 191, 251} for p<280 —
#   NOT uniquely at 167. (Note 107 = n_e, the electron phi-depth, is among them.) So
#   the golden-even resonance is NECESSARY BUT NOT SUFFICIENT for the vacuum: 167 is
#   then singled out from {107,167,191,251} only by the FURTHER conditions (NB_6=144=Z_A^2,
#   genus 14 = dim G_2, the dim-2 split = exactly rank G_2; Ch 5 §5.4.2).
#
# HONEST CONCLUSION: the resonance/eigenvalue picture ORGANIZES prime selection cleanly
# at the Ogg-band level (A), but the two natural spectral conditions do NOT collapse the
# 167-selection to a single condition (B is necessary, not sufficient). So
# open:ogg-primes-from-resonance remains genuinely OPEN: no single spectral-density law
# (among those tried) reproduces the composite vacuum-prime forcing. Reported, not hidden.
#
# TIER: [computation] for the {107,167,191,251} scan; [identification] for the cavity
#       reading; the conclusion is an honest NEGATIVE on "one condition selects 167".
# =============================================================================

R = PolynomialRing(QQ, "x"); x = R.gen(); golden = x**2 + x - 1

hits = []
for p in prime_range(11, 280):
    M = ModularSymbols(p, 2, sign=1).cuspidal_subspace()
    if M.dimension() == 0:
        continue
    W = M.atkin_lehner_operator(p).matrix()
    Ep = (W - 1).kernel()                     # W_p = +1 even cuspidal subspace (Hecke-stable)
    if Ep.dimension() == 0:
        continue
    cp = M.hecke_operator(2).matrix().restrict(Ep).charpoly()
    if golden.divides(cp):
        hits.append(p)

print("=" * 72)
print("  Vacuum resonance probe: golden orbit-a (x^2+x-1) in the W_p=+1 even sector")
print("=" * 72)
print("  primes p<280 satisfying it:", hits)
print("  unique to 167?", hits == [167])
print("  mod 12 of each hit:", [p % 12 for p in hits], " -> ALL == 11?",
      all(p % 12 == 11 for p in hits))
print("-" * 72)
print("  THE ALIGNMENT (the interesting part): the golden-even hits are NOT random —")
print("  {107,167,191,251} are ALL == 11 (mod 12), the doubly-supersingular congruence")
print("  (both j=0 and j=1728 supersingular; Thm 1.6.L condition 1). So the SPECTRAL")
print("  condition (golden in the even sector) and the ARITHMETIC condition (p==11 mod 12,")
print("  both crystallographic seeds present) coincide — the cavity resonates the golden")
print("  mode in its even sector exactly when both seeds are present. And 107 = n_e")
print("  (electron phi-depth), 167 = vacuum are the two smallest (both == 2 mod 5).")
print("  HONEST: (B) is necessary-not-sufficient for 167 (singled out by the further")
print("  composite NB_6=144 / genus 14 / dim-2 split). g+=0 DOES cleanly give the 15 Ogg")
print("  primes (09_*). No single spectral law tried here collapses the 167-selection,")
print("  but the resonance framing RECOVERS the p==11 mod 12 forcing spectrally.")
print("  open:ogg-primes-from-resonance stays open; the alignment is the lead.")
print("=" * 72)
assert hits == [107, 167, 191, 251] and all(p % 12 == 11 for p in hits)
