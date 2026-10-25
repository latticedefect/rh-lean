import OAI.Bridge.StrongFront

/-!
# The `√q` front (2026-10-20)

With exponential decay of the target theta at 0, `‖f(x)‖ ≤ C·e^{−c/x}` (`StrongFront.lattice_theta_exp_small`),
the small-`t` Mellin piece is exponentially small in `√q`:

`‖R_r‖ ≤ (2C/(3c√q))·e^{−c√q/4}`   (`norm_smallPiece_le_exp`, **proved** from the decay hypothesis).

So every zero of a CM strip level satisfies

`‖L(η, ρ)‖ ≤ ‖1/Γ(ρ)‖·((2C/(3c√q))·e^{−c√q/4} + 480·X³·e^{−N/(4X)}·tailConst R)`   (`strip_zero_pinned_exp`).

Since `‖1/Γ(σ + it)‖ ≈ e^{π|t|/2}`, the front is at `|t| ≈ (c/(2π))√q`: the `√q` front the data shows.
-/

namespace OAI

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped Real

namespace Bridge.StrongFrontExp
open SevenEighths SevenEighths.HeckeFamily Bridge.CMWindow Bridge.CMStrip Bridge.StrongFront

variable {η : Character}

/-- `e^{−a/t} ≤ e^{−a/2}·(2t/a)` for `0 < t ≤ 1`, `0 < a`. -/
lemma exp_neg_div_le {a t : ℝ} (ha : 0 < a) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Real.exp (-(a / t)) ≤ Real.exp (-(a / 2)) * (2 * t / a) := by
  have h1 : Real.exp (-(a / t)) = Real.exp (-(a / (2 * t))) * Real.exp (-(a / (2 * t))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have h2 : Real.exp (-(a / (2 * t))) ≤ Real.exp (-(a / 2)) := by
    apply Real.exp_le_exp.mpr
    have : a / 2 ≤ a / (2 * t) := by
      apply div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)
    linarith
  have h3 : Real.exp (-(a / (2 * t))) ≤ 2 * t / a := by
    have hy : 0 < a / (2 * t) := by positivity
    have hexp := Real.add_one_le_exp (a / (2 * t))
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    linarith
  rw [h1]
  calc Real.exp (-(a / (2 * t))) * Real.exp (-(a / (2 * t)))
      ≤ Real.exp (-(a / 2)) * (2 * t / a) :=
        mul_le_mul h2 h3 (Real.exp_pos _).le (Real.exp_pos _).le
    _ = _ := rfl

/-- **The small-`t` piece is exponentially small in `√q`** under exponential theta decay. -/
lemma norm_smallPiece_le_exp (hη : η.residue ≠ 1) {q C c τ₀ : ℝ} (hq : 0 < q) (hC : 0 ≤ C) (hc : 0 < c)
    (hf : ∀ x : ℝ, 0 < x → x ≤ τ₀ → ‖(HeckeTheta.pair (coefficients η)).f x‖ ≤ C * Real.exp (-c / x))
    (hτ : 2 / Real.sqrt q ≤ τ₀) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖smallPiece (η := η) q s‖ ≤ 2 * C / (3 * (c * Real.sqrt q)) * Real.exp (-(c * Real.sqrt q / 4)) := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  set c' : ℝ := 2 / Real.sqrt q with hc'
  have hc'0 : 0 < c' := by positivity
  set a : ℝ := c / c' with ha
  have ha0 : 0 < a := by positivity
  have ha_eq : a = c * Real.sqrt q / 2 := by rw [ha, hc']; field_simp
  have hmeas : MeasureTheory.volume (Set.Ioc (0 : ℝ) 1) < ⊤ := by simp
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖theta (ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η)) q t * (t : ℂ) ^ (s - 1)‖ ≤
        C / 6 * (Real.exp (-(a / 2)) * (2 / a)) := by
    intro t ht
    obtain ⟨ht0, ht1⟩ := ht
    rw [theta_a_eq hη hq ht0, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hf' := hf (c' * t) (by positivity) (by nlinarith)
    have h6 : ‖(6 : ℂ)⁻¹‖ = 1 / 6 := by simp
    rw [h6, Complex.sub_re, Complex.one_re]
    have hdiv : -c / (c' * t) = -(a / t) := by rw [ha]; field_simp
    rw [hdiv] at hf'
    have hE := exp_neg_div_le ha0 ht0 ht1
    have hpow : t ^ (s.re - 1) * t ≤ 1 := by
      rw [Real.rpow_sub_one ht0.ne', div_mul_cancel₀ _ ht0.ne']
      exact Real.rpow_le_one ht0.le ht1 hs
    have htp : 0 ≤ t ^ (s.re - 1) := Real.rpow_nonneg ht0.le _
    calc 1 / 6 * ‖(HeckeTheta.pair (coefficients η)).f (c' * t)‖ * t ^ (s.re - 1)
        ≤ 1 / 6 * (C * (Real.exp (-(a / 2)) * (2 * t / a))) * t ^ (s.re - 1) := by
          gcongr; exact hf'.trans (mul_le_mul_of_nonneg_left hE hC)
      _ = C / 6 * (Real.exp (-(a / 2)) * (2 / a)) * (t ^ (s.re - 1) * t) := by ring
      _ ≤ C / 6 * (Real.exp (-(a / 2)) * (2 / a)) * 1 := by gcongr
      _ = _ := mul_one _
  have h := norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume) hmeas hbound
  have hfinal : C / 6 * (Real.exp (-(a / 2)) * (2 / a)) =
      2 * C / (3 * (c * Real.sqrt q)) * Real.exp (-(c * Real.sqrt q / 4)) := by
    rw [ha_eq]
    have : c * Real.sqrt q / 2 / 2 = c * Real.sqrt q / 4 := by ring
    rw [this]; field_simp; ring
  simpa [smallPiece, Measure.real, hfinal] using h

/-- **The `√q` front.** Every zero of a CM strip level is pinned to `L(η, s)` within an error that is exponentially
small in `√q`, times `‖1/Γ(ρ)‖`. -/
theorem strip_zero_pinned_exp (hη : η.residue ≠ 1) (Lv : StripLevel η) (hc6 : Lv.c = 6)
    (hX : 1 ≤ scale Lv.q) (hy : scale Lv.q ≤ Lv.N)
    (ha : ∀ n, ‖ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η) n‖ ≤ 1 * (n : ℝ) ^ 2)
    {C c τ₀ : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hf : ∀ x : ℝ, 0 < x → x ≤ τ₀ → ‖(HeckeTheta.pair (coefficients η)).f x‖ ≤ C * Real.exp (-c / x))
    (hτ : 2 / Real.sqrt Lv.q ≤ τ₀)
    {ρ : ℂ} (hρ : 0 < ρ.re) {R G : ℝ} (hR : 1 ≤ R) (hρR : ρ.re ≤ R + 1)
    (hG : ‖(Complex.Gamma ρ)⁻¹‖ ≤ G) (hzero : Lv.F ρ = 0) :
    ‖LFunction η ρ‖ ≤ G * (2 * C / (3 * (c * Real.sqrt Lv.q)) * Real.exp (-(c * Real.sqrt Lv.q / 4)) +
      480 * (scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) * tailConst R)) := by
  have h := norm_F_sub_L_le_of hη Lv hc6 hX hy ha hρ hR hρR hG
    (norm_smallPiece_le_exp hη Lv.q_pos hC hc hf hτ hρ.le)
  rwa [hzero, zero_sub, norm_neg] at h

/-- **The `√q` front, from the level data alone.** There are constants `C, c > 0` and `τ₀ > 0`, depending only on
`η`, such that at every CM strip level with `2/√q ≤ τ₀`, every zero `ρ` satisfies
`‖L(η, ρ)‖ ≤ ‖1/Γ(ρ)‖·((2C/(3c√q))·e^{−c√q/4} + window tail)`. -/
theorem strip_zero_pinned_sqrt (hη : η.residue ≠ 1) :
    ∃ C c τ₀ : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < τ₀ ∧ ∀ Lv : StripLevel η, Lv.c = 6 →
      1 ≤ scale Lv.q → scale Lv.q ≤ Lv.N →
      (∀ n, ‖ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η) n‖ ≤ 1 * (n : ℝ) ^ 2) →
      2 / Real.sqrt Lv.q ≤ τ₀ → ∀ ρ : ℂ, 0 < ρ.re → ∀ R G : ℝ, 1 ≤ R → ρ.re ≤ R + 1 →
      ‖(Complex.Gamma ρ)⁻¹‖ ≤ G → Lv.F ρ = 0 →
      ‖LFunction η ρ‖ ≤ G * (2 * C / (3 * (c * Real.sqrt Lv.q)) * Real.exp (-(c * Real.sqrt Lv.q / 4)) +
        480 * (scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) * tailConst R)) := by
  obtain ⟨C, c, τ₀, hc, hτ₀, hC, hf⟩ := lattice_theta_exp_small hη
  exact ⟨C, c, τ₀, hC, hc, hτ₀, fun Lv hc6 hX hy ha hτ ρ hρ R G hR hρR hG hzero =>
    strip_zero_pinned_exp hη Lv hc6 hX hy ha hC hc hf hτ hρ hR hρR hG hzero⟩

end Bridge.StrongFrontExp

end

end OAI

#print axioms OAI.Bridge.StrongFrontExp.norm_smallPiece_le_exp
#print axioms OAI.Bridge.StrongFrontExp.strip_zero_pinned_exp
#print axioms OAI.Bridge.StrongFrontExp.strip_zero_pinned_sqrt
