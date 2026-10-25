import Mathlib

/-!
# `LineShift` — W3 stage 2b (landed 2026-07-05)

The rectangle contour assembled: for an integrand analytic on the closed
strip with window-type decay, the vertical line integrals at `Re = a` and
`Re = b` agree. Generic (no project dependencies); every term of the
formula's evaluation walks through this lemma. Grinder-proved, verified;
trio only.
-/

namespace RiemannHypothesis.GuinandWeil

open Complex MeasureTheory Filter Set
open scoped Topology

/-- W3 stage 2b — line shift for an analytic integrand.  The two whole-line
vertical integrals of an `F` differentiable on the closed strip `a ≤ Re ≤ b`
with `C/(1+τ²)` decay agree.  Rectangle Cauchy–Goursat at heights `±T`, edges
killed as `T → ∞`. -/
theorem lineShift_of_differentiable (F : ℂ → ℂ) (a b : ℝ) (hab : a ≤ b)
    (hd : ∀ z : ℂ, z.re ∈ Set.Icc a b → DifferentiableAt ℂ F z)
    (hdecay : ∃ C : ℝ, ∀ σ ∈ Set.Icc a b, ∀ τ : ℝ,
      ‖F (σ + τ * Complex.I)‖ ≤ C / (1 + τ ^ 2)) :
    (∫ τ : ℝ, F (a + τ * Complex.I)) = ∫ τ : ℝ, F (b + τ * Complex.I) := by
  obtain ⟨C, hC⟩ := hdecay
  set La : ℂ := ∫ τ : ℝ, F (a + τ * Complex.I) with hLa
  set Lb : ℂ := ∫ τ : ℝ, F (b + τ * Complex.I) with hLb
  -- Continuity along the two vertical lines.
  have hcont_a : Continuous (fun τ : ℝ => F (a + τ * Complex.I)) := by
    rw [continuous_iff_continuousAt]
    intro τ
    have hg : ContinuousAt (fun s : ℝ => (a + s * Complex.I : ℂ)) τ := by fun_prop
    have hre : (a + τ * Complex.I : ℂ).re ∈ Set.Icc a b := by
      have : (a + τ * Complex.I : ℂ).re = a := by simp
      rw [this]; exact Set.mem_Icc.mpr ⟨le_refl a, hab⟩
    have hFat : ContinuousAt F ((fun s : ℝ => (a + s * Complex.I : ℂ)) τ) :=
      (hd _ hre).continuousAt
    exact ContinuousAt.comp (f := fun s : ℝ => (a + s * Complex.I : ℂ)) hFat hg
  have hcont_b : Continuous (fun τ : ℝ => F (b + τ * Complex.I)) := by
    rw [continuous_iff_continuousAt]
    intro τ
    have hg : ContinuousAt (fun s : ℝ => (b + s * Complex.I : ℂ)) τ := by fun_prop
    have hre : (b + τ * Complex.I : ℂ).re ∈ Set.Icc a b := by
      have : (b + τ * Complex.I : ℂ).re = b := by simp
      rw [this]; exact Set.mem_Icc.mpr ⟨hab, le_refl b⟩
    have hFat : ContinuousAt F ((fun s : ℝ => (b + s * Complex.I : ℂ)) τ) :=
      (hd _ hre).continuousAt
    exact ContinuousAt.comp (f := fun s : ℝ => (b + s * Complex.I : ℂ)) hFat hg
  -- Integrability along the two vertical lines (dominated by `C/(1+τ²)`).
  have hint_a : Integrable (fun τ : ℝ => F (a + τ * Complex.I)) := by
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C)
      hcont_a.aestronglyMeasurable ?_
    filter_upwards with τ
    have := hC a (Set.mem_Icc.mpr ⟨le_refl a, hab⟩) τ
    rwa [div_eq_mul_inv] at this
  have hint_b : Integrable (fun τ : ℝ => F (b + τ * Complex.I)) := by
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C)
      hcont_b.aestronglyMeasurable ?_
    filter_upwards with τ
    have := hC b (Set.mem_Icc.mpr ⟨hab, le_refl b⟩) τ
    rwa [div_eq_mul_inv] at this
  -- Envelope tendsto helpers.
  have hden : Tendsto (fun T : ℝ => 1 + T ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num))
  have hinv : Tendsto (fun T : ℝ => (1 + T ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hden
  have henv : Tendsto (fun T : ℝ => C / (1 + T ^ 2)) atTop (𝓝 0) := by
    have h := hinv.const_mul C
    simpa [div_eq_mul_inv] using h
  have hg0 : Tendsto (fun T : ℝ => C / (1 + T ^ 2) * |b - a|) atTop (𝓝 0) := by
    simpa using henv.mul_const |b - a|
  -- Horizontal edges die.
  have htop0 : Tendsto (fun T : ℝ => ∫ x in a..b, F (x + T * Complex.I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun T => ?_) hg0
    have hpt : ∀ x ∈ Set.uIoc a b, ‖F (x + T * Complex.I)‖ ≤ C / (1 + T ^ 2) := by
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      exact hC x (Set.Ioc_subset_Icc_self hx) T
    exact intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hbot0 : Tendsto (fun T : ℝ => ∫ x in a..b, F (x + (-T) * Complex.I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun T => ?_) hg0
    have hpt : ∀ x ∈ Set.uIoc a b, ‖F (x + (-T) * Complex.I)‖ ≤ C / (1 + T ^ 2) := by
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      have h := hC x (Set.Ioc_subset_Icc_self hx) (-T)
      rw [show (1 + (-T) ^ 2 : ℝ) = 1 + T ^ 2 from by ring] at h
      simpa using h
    exact intervalIntegral.norm_integral_le_of_norm_le_const hpt
  -- Vertical truncated integrals converge to the whole-line integrals.
  have hneg : Tendsto (fun T : ℝ => -T) atTop atBot := tendsto_neg_atTop_atBot
  have hpos : Tendsto (fun T : ℝ => T) atTop atTop := tendsto_id
  have hVa : Tendsto (fun T : ℝ => ∫ y in (-T)..T, F (a + y * Complex.I)) atTop (𝓝 La) :=
    intervalIntegral_tendsto_integral hint_a hneg hpos
  have hVb : Tendsto (fun T : ℝ => ∫ y in (-T)..T, F (b + y * Complex.I)) atTop (𝓝 Lb) :=
    intervalIntegral_tendsto_integral hint_b hneg hpos
  -- The rectangle Cauchy–Goursat identity at heights ±T.
  have hrect : ∀ T : ℝ,
      (∫ x in a..b, F (x + (-T) * Complex.I)) - (∫ x in a..b, F (x + T * Complex.I))
        + Complex.I • (∫ y in (-T)..T, F (b + y * Complex.I))
        - Complex.I • (∫ y in (-T)..T, F (a + y * Complex.I)) = 0 := by
    intro T
    have H := integral_boundary_rect_eq_zero_of_differentiableOn F
      (a + (-T) * Complex.I) (b + T * Complex.I) (by
        intro p hp
        rw [Complex.mem_reProdIm] at hp
        have hre : p.re ∈ Set.Icc a b := by
          have h1 := hp.1
          simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, neg_zero,
            mul_zero, mul_one, sub_zero, add_zero] at h1
          rwa [Set.uIcc_of_le hab] at h1
        exact (hd p hre).differentiableWithinAt)
    simpa only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.neg_im, neg_zero, mul_zero, mul_one, sub_zero, zero_mul, add_zero, zero_add,
      Complex.ofReal_neg] using H
  -- Combine: left vertical edge tends to two limits, hence they agree.
  have hcomb : Tendsto (fun T : ℝ =>
      (∫ x in a..b, F (x + (-T) * Complex.I)) - (∫ x in a..b, F (x + T * Complex.I))
        + Complex.I • (∫ y in (-T)..T, F (b + y * Complex.I))) atTop
      (𝓝 (0 - 0 + Complex.I • Lb)) :=
    (hbot0.sub htop0).add (hVb.const_smul Complex.I)
  have e2 : Tendsto (fun T : ℝ => Complex.I • (∫ y in (-T)..T, F (a + y * Complex.I))) atTop
      (𝓝 (0 - 0 + Complex.I • Lb)) := by
    refine hcomb.congr' ?_
    filter_upwards with T
    exact sub_eq_zero.mp (hrect T)
  have e1 : Tendsto (fun T : ℝ => Complex.I • (∫ y in (-T)..T, F (a + y * Complex.I))) atTop
      (𝓝 (Complex.I • La)) := hVa.const_smul Complex.I
  have huniq : Complex.I • La = 0 - 0 + Complex.I • Lb := tendsto_nhds_unique e1 e2
  simp only [smul_eq_mul, sub_zero, zero_add] at huniq
  exact mul_left_cancel₀ Complex.I_ne_zero huniq

end RiemannHypothesis.GuinandWeil
