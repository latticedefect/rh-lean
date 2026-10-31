import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# No positive floor for a prime cosine sum at high frequency (2026-10-31; Tom: "try the high frequency comparison")

LSP-checked at the pin (pure trio). A finite cosine sum with positive frequencies has bounded running integral
(`abs_integral_cosSum_le`), so it cannot stay `≥ ε > 0` on a half-line (`no_positive_floor`). Applied to
`P_{1,x} − P_{φ,x^φ}` (frequencies `log n`, `log n / φ`): the golden kernel inequality cannot hold pointwise with a
positive margin at high frequency. Intake (not built).
-/

open MeasureTheory

namespace RH.Thesis.GoldenHighFreq

theorem abs_integral_cos_le {a : ℝ} (ha : 0 < a) (T : ℝ) :
    |∫ τ in (0 : ℝ)..T, Real.cos (τ * a)| ≤ 1 / a := by
  have h : ∫ τ in (0 : ℝ)..T, Real.cos (τ * a) = Real.sin (T * a) / a := by
    have := intervalIntegral.integral_comp_mul_right (fun u => Real.cos u) (ne_of_gt ha) (a := 0) (b := T)
    simp only [zero_mul] at this
    rw [this, integral_cos, Real.sin_zero, sub_zero, smul_eq_mul]
    field_simp
  rw [h, abs_div, abs_of_pos ha]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) ha.le

theorem abs_integral_cosSum_le (s : Finset ℕ) (c a : ℕ → ℝ) (ha : ∀ n ∈ s, 0 < a n) (T : ℝ) :
    |∫ τ in (0 : ℝ)..T, ∑ n ∈ s, c n * Real.cos (τ * a n)| ≤ ∑ n ∈ s, |c n| / a n := by
  rw [intervalIntegral.integral_finsetSum]
  · calc |∑ n ∈ s, ∫ τ in (0 : ℝ)..T, c n * Real.cos (τ * a n)|
        ≤ ∑ n ∈ s, |∫ τ in (0 : ℝ)..T, c n * Real.cos (τ * a n)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ s, |c n| / a n := by
        apply Finset.sum_le_sum
        intro n hn
        rw [intervalIntegral.integral_const_mul, abs_mul]
        calc |c n| * |∫ τ in (0 : ℝ)..T, Real.cos (τ * a n)| ≤ |c n| * (1 / a n) :=
              mul_le_mul_of_nonneg_left (abs_integral_cos_le (ha n hn) T) (abs_nonneg _)
          _ = |c n| / a n := by ring
  · intro n _
    exact (continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _

/-- **No positive floor at high frequency.** -/
theorem no_positive_floor (s : Finset ℕ) (c a : ℕ → ℝ) (ha : ∀ n ∈ s, 0 < a n) {τ₁ ε : ℝ} (hε : 0 < ε) :
    ¬ ∀ τ, τ₁ ≤ τ → ε ≤ ∑ n ∈ s, c n * Real.cos (τ * a n) := by
  intro hfl
  set B := ∑ n ∈ s, |c n| / a n
  set f : ℝ → ℝ := fun τ => ∑ n ∈ s, c n * Real.cos (τ * a n) with hfdef
  have hf : Continuous f := continuous_finsetSum _ fun n _ =>
    continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))
  have hB : 0 ≤ B := Finset.sum_nonneg fun n hn => div_nonneg (abs_nonneg _) (ha n hn).le
  set T := τ₁ + (2 * B + 1) / ε
  have hpos : 0 ≤ (2 * B + 1) / ε := by positivity
  have hT : τ₁ ≤ T := by simp only [T]; linarith
  have hlow : ∫ τ in τ₁..T, ε ≤ ∫ τ in τ₁..T, f τ :=
    intervalIntegral.integral_mono_on hT (intervalIntegrable_const (μ := volume))
      (hf.intervalIntegrable _ _) (fun τ hτ => hfl τ hτ.1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
  have hsplit : ∫ τ in τ₁..T, f τ = (∫ τ in (0:ℝ)..T, f τ) - ∫ τ in (0:ℝ)..τ₁, f τ := by
    rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  have h1 := abs_integral_cosSum_le s c a ha T
  have h2 := abs_integral_cosSum_le s c a ha τ₁
  have hTε : (T - τ₁) * ε = 2 * B + 1 := by simp only [T]; field_simp; ring
  rw [hsplit, hTε] at hlow
  linarith [abs_le.mp h1, abs_le.mp h2]

end RH.Thesis.GoldenHighFreq
