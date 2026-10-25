import OAI.Bridge.Front
import OAI.Bridge.CMStrip

/-!
# The front at the CM strip levels, from the level data (2026-10-20)

`Front` places a level's zeros given a rate. Here the rate is not assumed: `CMStrip.norm_F_sub_L_le` proves it
level by level, from the Fricke identity, the vanishing dual window, Deligne and the theta tail:

`‖F_p(s) − L(η, s)‖ ≤ ‖1/Γ(s)‖·ε_p`, with `ε_p = C·(2/√q)/6 + 480·X³·e^{−N/(4X)}·tailConst R` and `X = √q/2π`.

* `strip_zero_pinned` (**proved**): every zero `ρ` of the level satisfies `‖L(η, ρ)‖ ≤ ‖1/Γ(ρ)‖·ε_p`.
* `strip_zero_free` (**proved**): wherever `‖L(η, s)‖ > ‖1/Γ(s)‖·ε_p`, the level has no zero.

Since `‖1/Γ(σ + it)‖` grows like `e^{π|t|/2}`, a level zero is either within `ε_p`-reach of a zero of `L(η, s)` or
above the height where `e^{π|t|/2}·ε_p` reaches `|L(η, s)|`. That is the front, proved from the level data.
-/

namespace OAI

noncomputable section

namespace Bridge.FrontStrip
open SevenEighths SevenEighths.HeckeFamily Bridge.CMWindow Bridge.CMStrip

variable {η : Character}

/-- **Every zero of a CM strip level is pinned to `L(η, s)` within `‖1/Γ‖·ε_p`.** -/
theorem strip_zero_pinned (hη : η.residue ≠ 1) (Lv : StripLevel η) (hc : Lv.c = 6)
    (hX : 1 ≤ scale Lv.q) (hy : scale Lv.q ≤ Lv.N)
    (ha : ∀ n, ‖ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η) n‖ ≤ 1 * (n : ℝ) ^ 2)
    {C τ₀ : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x : ℝ, 0 < x → x ≤ τ₀ → ‖(HeckeTheta.pair (coefficients η)).f x‖ ≤ C * x)
    (hτ : 2 / Real.sqrt Lv.q ≤ τ₀)
    {ρ : ℂ} (hρ : 0 < ρ.re) {R G : ℝ} (hR : 1 ≤ R) (hρR : ρ.re ≤ R + 1)
    (hG : ‖(Complex.Gamma ρ)⁻¹‖ ≤ G) (hzero : Lv.F ρ = 0) :
    ‖LFunction η ρ‖ ≤
      G * (C * (2 / Real.sqrt Lv.q) / 6 +
        480 * (scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) * tailConst R)) := by
  have h := norm_F_sub_L_le hη Lv hc hX hy ha hC hf hτ hρ hR hρR hG
  rwa [hzero, zero_sub, norm_neg] at h

/-- **Zero-free where the limit beats the level error.** -/
theorem strip_zero_free (hη : η.residue ≠ 1) (Lv : StripLevel η) (hc : Lv.c = 6)
    (hX : 1 ≤ scale Lv.q) (hy : scale Lv.q ≤ Lv.N)
    (ha : ∀ n, ‖ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η) n‖ ≤ 1 * (n : ℝ) ^ 2)
    {C τ₀ : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x : ℝ, 0 < x → x ≤ τ₀ → ‖(HeckeTheta.pair (coefficients η)).f x‖ ≤ C * x)
    (hτ : 2 / Real.sqrt Lv.q ≤ τ₀)
    {s : ℂ} (hs : 0 < s.re) {R G : ℝ} (hR : 1 ≤ R) (hsR : s.re ≤ R + 1)
    (hG : ‖(Complex.Gamma s)⁻¹‖ ≤ G)
    (hbeat : G * (C * (2 / Real.sqrt Lv.q) / 6 +
        480 * (scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) * tailConst R)) <
      ‖LFunction η s‖) :
    Lv.F s ≠ 0 := fun h0 =>
  absurd (strip_zero_pinned hη Lv hc hX hy ha hC hf hτ hs hR hsR hG h0) (not_le.mpr hbeat)

end Bridge.FrontStrip

end

end OAI

#print axioms OAI.Bridge.FrontStrip.strip_zero_pinned
#print axioms OAI.Bridge.FrontStrip.strip_zero_free
