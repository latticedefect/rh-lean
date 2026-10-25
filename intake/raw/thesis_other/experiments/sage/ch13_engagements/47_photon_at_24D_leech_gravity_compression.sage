# =============================================================================
# 47_photon_at_24D_leech_gravity_compression.sage  --  the photon is at 24D (Tom): the Leech theta, and
#   gravity compresses it down the cascade. Work the ζ question at the RIGHT level, with rigour.
#
#   At 24D (the Leech top of the cascade 24→16→8→3+1) the SMOOTH/photon mode is the Leech theta:
#       Θ_Λ = E₁₂ − (65520/691) Δ      (weight 12, level 1; Leech has NO norm-2 vectors ⇒ q¹ coeff = 0).
#   UNLIKE every middle rung (8,16: pure vacuum, 0 cusp forms), 24D HAS a cuspidal partner: Δ (Ramanujan τ).
#   - E₁₂ (Eisenstein / ζ-spine): a_p = σ₁₁(p) = 1 + p¹¹ ;  L(E₁₂,s) = ζ(s)ζ(s−11).  OFF the weight-12 band
#     (σ₁₁(p) = 1+p¹¹ ≫ 2p^{11/2}) — the unbounded ζ-spine.
#   - Δ (cusp form): a_p = τ(p) ;  |τ(p)| ≤ 2 p^{11/2} (DELIGNE — the original Ramanujan conjecture). ON the band.
#   - σ₁₁(p) ≡ τ(p) (mod 691) — why the Leech combination carries 691 (Ramanujan congruence / Herbrand–Ribet).
#
#   THE QUESTION (rigorous): does the 24D photon's cuspidal partner Δ (on the line) + gravity-compression
#   transfer the Deligne bound to the E₁₂/ζ component, putting ζ on the line?
#   THE TEST: is the link σ₁₁ ↔ τ a ZERO-level relation (would transfer RH) or a VALUE/coefficient-level one
#   (the mod-691 congruence — would NOT)? And is Θ_Λ a Hecke eigenform (Euler product, zeros = ζ's) or a sum?
# =============================================================================
from sage.all import (EisensteinForms, CuspForms, ModularForms, sigma, prime_range, Integer,
                      RR, sqrt, PowerSeriesRing, QQ, gcd)

print("="*84); print(" 47  the photon at 24D — the Leech theta, gravity compression, and ζ (rigorous)"); print("="*84)

# ---- build E12, Delta, and the Leech theta Θ_Λ = E12 - (65520/691) Δ ----
PR=60
M=ModularForms(1,12); E12=M.eisenstein_subspace().0.qexp(PR); Delta=CuspForms(1,12).0.qexp(PR)
c=QQ(65520)/QQ(691)
# normalize E12 to constant term 1
E12n = E12/E12[0]
Theta = E12n - c*Delta
print(f"\n (1) Leech theta Θ_Λ = E₁₂ − (65520/691)Δ:  c = 65520/691 = {c}")
print(f"     q-expansion: {Theta.add_bigoh(8)}")
print(f"     q¹ coeff = {Theta[1]} (Leech has NO norm-2 vectors ⇒ must be 0): {Theta[1]==0}")
print(f"     q² coeff = {Theta[2]} (= 196560 = Leech kissing number 240·7·9·13): {Theta[2]==196560}")

# ---- the photon (E12) is OFF the band; Δ (Deligne) is ON ----
print("\n (2) Satake at 24D (weight 12, band 2p^{11/2}):  E₁₂ (ζ-spine) OFF, Δ ON")
print("   p    σ₁₁(p)=1+p¹¹ (E₁₂)        2p^{11/2}        τ(p) (Δ)        |τ(p)|≤2p^{11/2}?   σ₁₁≡τ mod 691?")
print("   "+"-"*86)
tau = Delta
for p in [2,3,5,7,11]:
    s11=1+p**11; band=2*float(RR(p)**(RR(11)/2)); tp=int(tau[p])
    print(f"   {p:>2}   {int(s11):>16}     {band:14.1f}   {tp:>14}      {str(abs(tp)<=band):>5}            {(s11-tp)%691==0}")
print("   ⇒ E₁₂ (the ζ-spine, σ₁₁=1+p¹¹) is FAR off the band (unbounded); Δ (τ) is on it (Deligne); they agree mod 691.")

# ---- is Θ_Λ a Hecke eigenform (Euler product) or a sum? ----
# Hecke eigenform test: a_2·a_3 =? a_6 (multiplicativity). For E12: σ11 multiplicative; for Δ: τ multiplicative;
# but the SUM E12 - cΔ is NOT multiplicative (a sum of two eigenforms with different eigenvalues).
a2,a3,a6 = Theta[2],Theta[3],Theta[6]
print(f"\n (3) is the 24D photon Θ_Λ a Hecke eigenform (Euler product ⇒ zeros tied to ζ)?")
print(f"     multiplicativity a₂·a₃ =? a₆ :  {a2}·{a3} = {a2*a3}  vs a₆ = {a6}  ⇒ equal? {a2*a3==a6}")
print(f"     ⇒ Θ_Λ is NOT a Hecke eigenform — it is the SUM E₁₂ − cΔ of two different eigenforms. Its L-function")
print(f"       does NOT have an Euler product, so its 'zeros' are not ζ's; ζ enters only through the E₁₂ summand.")

print("\n"+"="*84)
print(" READ — the photon at 24D, worked rigorously:")
print(" * The 24D photon (Leech theta) = E₁₂ − (65520/691)Δ DOES carry a cuspidal, Deligne-bounded partner Δ —")
print("   the only cascade rung where the ζ-spine has a rough partner (§13.1.8). Δ is on the line; E₁₂ (ζ) is not.")
print(" * BUT the link σ₁₁ ≡ τ (mod 691) is a CONGRUENCE OF FOURIER COEFFICIENTS (a VALUE-level / Herbrand–Ribet")
print("   relation), NOT a relation of L-function ZEROS. And Θ_Λ is a SUM of two eigenforms, not a Hecke eigenform,")
print("   so it has no Euler product to transfer Deligne's bound from Δ's Satake to E₁₂'s (ζ's).")
print(" * Gravity-compression (24→4) moves E₁₂→E₄→λ=3 — the ζ-spine at each weight (ζ(s)ζ(s−(k−1))) — but ζ(s) is")
print("   the COMMON factor and the shift k−1 (the unbounded part) just changes; no compression bounds the ζ(s) factor.")
print(" ⇒ HONEST: working at the right level (24D, the photon's real home) CONFIRMS the obstruction rather than breaking")
print("   it — the 24D cuspidal partner Δ links to ζ at the VALUE level (mod 691), not the ZERO level. This is exactly")
print("   §13.1.8 / issue 0006's 'value not zero, tested-negative' — now verified rigorously at 24D. ζ-RH still open.")
print("="*84)
