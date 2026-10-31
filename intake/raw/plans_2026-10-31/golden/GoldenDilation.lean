import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_DigammaSeries_hasSum_digamma_of_re_pos
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# The golden dilation pair on the archimedean energy (2026-10-31; Tom: "the stretching which we know is the phi and 1/phi")

On the frozen `RH.Thesis.archKernel` / `cosTransform`, checked through the Lean LSP at the pin (all pure trio):
* `archKernel_mono`: `k(τ) = Re ψ(¼ + iτ/2) − log π` is increasing on `τ ≥ 0` (from the sealed
  `RH.DigammaSeries.hasSum_digamma_of_re_pos`: every series term increases with `τ²`).
* `cosTransform_dilate`: `ĝ(·/λ)(τ) = λ ĝ(λτ)`; `archEnergy_dilate`: `E(g(·/λ)) = λ ∫₀^∞ ĝ(u)² k(u/λ) du`.
* `golden_two_sided`: stretching by `φ` gives `E(g_φ) ≤ φ E(g)`, shrinking by `1/φ` gives `φ⁻¹ E(g) ≤ E(g_{1/φ})`
  (integrability of the three archimedean integrands taken as hypotheses).
For a wide window `g` and its shrunken copy `h = g_{1/φ}` both halves read `E(g) ≤ φ E(h)`; the floor under `E(g)` against
the primes is the open part. Intake (not built).
-/

open Complex MeasureTheory RH.Thesis

namespace RH.Thesis.Golden

lemma term_re (τ : ℝ) (m : ℕ) :
    (((m : ℂ) + 1)⁻¹ - ((1 / 4 + (τ : ℂ) / 2 * I) + m)⁻¹).re
      = 1 / ((m : ℝ) + 1) - ((m : ℝ) + 1 / 4) / (((m : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2) := by
  rw [Complex.sub_re, Complex.inv_re, Complex.inv_re, Complex.normSq_apply, Complex.normSq_apply]
  simp
  ring_nf

/-- **The archimedean kernel is increasing on `τ ≥ 0`.** -/
theorem archKernel_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : archKernel a ≤ archKernel b := by
  have hs : ∀ τ : ℝ, HasSum (fun m : ℕ => 1 / ((m : ℝ) + 1) - ((m : ℝ) + 1 / 4) / (((m : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2))
      ((Complex.digamma (1 / 4 + (τ : ℂ) / 2 * I)).re + Real.eulerMascheroniConstant) := by
    intro τ
    have h := RH.DigammaSeries.hasSum_digamma_of_re_pos (z₀ := 1 / 4 + (τ : ℂ) / 2 * I) (by simp)
    have hr := (Complex.reCLM.hasSum h)
    simp only [Complex.reCLM_apply, Complex.add_re, Complex.ofReal_re] at hr
    refine hr.congr_fun ?_
    intro m
    exact (term_re τ m).symm
  have hle : ∀ m : ℕ, 1 / ((m : ℝ) + 1) - ((m : ℝ) + 1 / 4) / (((m : ℝ) + 1 / 4) ^ 2 + (a / 2) ^ 2)
      ≤ 1 / ((m : ℝ) + 1) - ((m : ℝ) + 1 / 4) / (((m : ℝ) + 1 / 4) ^ 2 + (b / 2) ^ 2) := by
    intro m
    have hm : (0 : ℝ) < (m : ℝ) + 1 / 4 := by positivity
    have hsq : (a / 2) ^ 2 ≤ (b / 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have : ((m : ℝ) + 1 / 4) / (((m : ℝ) + 1 / 4) ^ 2 + (b / 2) ^ 2)
        ≤ ((m : ℝ) + 1 / 4) / (((m : ℝ) + 1 / 4) ^ 2 + (a / 2) ^ 2) :=
      div_le_div_of_nonneg_left hm.le (by positivity) (by linarith)
    linarith
  have := hasSum_le hle (hs a) (hs b)
  unfold archKernel
  linarith

/-- **Stretching a window rescales its cosine transform**: `ĝ_λ(τ) = λ ĝ(λτ)` for `g_λ(w) = g(w/λ)`. -/
theorem cosTransform_dilate (g : ℝ → ℝ) {lam : ℝ} (hl : 0 < lam) (τ : ℝ) :
    cosTransform (fun w => g (w / lam)) τ = lam * cosTransform g (lam * τ) := by
  unfold cosTransform
  have h := Measure.integral_comp_div (fun u : ℝ => g u * Real.cos (lam * τ * u)) lam
  have hfun : (fun w : ℝ => g (w / lam) * Real.cos (τ * w))
      = fun w : ℝ => g (w / lam) * Real.cos (lam * τ * (w / lam)) := by
    funext w; congr 2; field_simp
  rw [hfun, h, abs_of_pos hl, smul_eq_mul]

/-- The archimedean energy `E(g) = ∫₀^∞ ĝ² k`. -/
noncomputable def archEnergy (g : ℝ → ℝ) : ℝ := ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ

/-- **The archimedean energy of a stretched window.** -/
theorem archEnergy_dilate (g : ℝ → ℝ) {lam : ℝ} (hl : 0 < lam) :
    archEnergy (fun w => g (w / lam)) = lam * ∫ u in Set.Ioi (0 : ℝ), cosTransform g u ^ 2 * archKernel (u / lam) := by
  unfold archEnergy
  set F : ℝ → ℝ := fun u => cosTransform g u ^ 2 * archKernel (u / lam) with hF
  have h1 : (fun τ => cosTransform (fun w => g (w / lam)) τ ^ 2 * archKernel τ)
      = fun τ => lam ^ 2 * F (lam * τ) := by
    funext τ
    rw [cosTransform_dilate g hl, hF]
    simp only
    rw [show lam * τ / lam = τ by field_simp]
    ring
  have h2 := integral_comp_mul_left_Ioi F 0 hl
  rw [mul_zero, smul_eq_mul] at h2
  rw [h1, integral_const_mul, h2]
  field_simp

/-- **The golden pair.** -/
theorem golden_two_sided (g : ℝ → ℝ)
    (hI : IntegrableOn (fun u => cosTransform g u ^ 2 * archKernel u) (Set.Ioi 0))
    (hIs : IntegrableOn (fun u => cosTransform g u ^ 2 * archKernel (u / Real.goldenRatio)) (Set.Ioi 0))
    (hIc : IntegrableOn (fun u => cosTransform g u ^ 2 * archKernel (u / Real.goldenRatio⁻¹)) (Set.Ioi 0)) :
    archEnergy (fun w => g (w / Real.goldenRatio)) ≤ Real.goldenRatio * archEnergy g ∧
      Real.goldenRatio⁻¹ * archEnergy g ≤ archEnergy (fun w => g (w / Real.goldenRatio⁻¹)) := by
  have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ1 : 1 ≤ Real.goldenRatio := Real.one_lt_goldenRatio.le
  constructor
  · rw [archEnergy_dilate g hφ]
    apply mul_le_mul_of_nonneg_left _ hφ.le
    apply setIntegral_mono_on hIs hI measurableSet_Ioi
    intro u hu
    have hu0 : 0 ≤ u := le_of_lt hu
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact archKernel_mono (div_nonneg hu0 hφ.le) (div_le_self hu0 hφ1)
  · rw [archEnergy_dilate g (inv_pos.mpr hφ)]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hφ).le
    apply setIntegral_mono_on hI hIc measurableSet_Ioi
    intro u hu
    have hu0 : 0 ≤ u := le_of_lt hu
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply archKernel_mono hu0
    rw [div_inv_eq_mul]
    exact le_mul_of_one_le_right hu0 hφ1

end RH.Thesis.Golden
