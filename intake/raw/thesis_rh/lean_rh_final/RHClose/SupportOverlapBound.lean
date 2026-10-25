/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RiemannHypothesis.CombBound

/-!
# Support-improved autocorrelation bounds

For a function supported in `[-h, h]`, translation by `u ≥ h` sends every
nonzero overlap (apart from one null endpoint) from the negative half-line to
the nonnegative half-line.  Applying `2|ab| ≤ a² + b²` on those two disjoint
pieces gives

`2 * |autocorr g u| ≤ ∫ w, g w ^ 2`.

This improves the unrestricted Cauchy--Schwarz estimate in
`RHClose.CombCeiling` by a
factor of two on the upper half of the autocorrelation support.  The final
theorem applies it termwise to the finite prime-comb tail
`log x / 2 ≤ log n`.
-/

namespace RHClose.SupportOverlapBound

open RiemannHypothesis MeasureTheory
open scoped ArithmeticFunction

noncomputable section

/-- The part of the truncated prime comb whose logarithmic shift is at least
the half-width of a level-`x` window. -/
def tailPrimeComb (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter
      (fun n : ℕ => Real.log x / 2 ≤ Real.log (n : ℝ)),
    PinningLemma.tooth n g

/-- The nonnegative arithmetic weight carried by `tailPrimeComb`. -/
def tailPrimeWeight (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter
      (fun n : ℕ => Real.log x / 2 ≤ Real.log (n : ℝ)),
    Λ n / Real.sqrt (n : ℝ)

theorem tailPrimeWeight_nonneg (x : ℝ) : 0 ≤ tailPrimeWeight x := by
  unfold tailPrimeWeight
  exact Finset.sum_nonneg fun n _ =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)

/-- **Half-mass overlap bound.**  If `g` is supported in `[-h,h]` and
`u ≥ h`, then translation by `u` has numerical radius at most `1/2` on this
support.  The strict support convention allows possible endpoint values; the
single endpoint not covered by the half-line split is discarded almost
everywhere. -/
theorem two_abs_autocorr_le_mass_of_support
    {g : ℝ → ℝ} {h u : ℝ}
    (hh : 0 ≤ h)
    (hu : h ≤ u)
    (hcont : Continuous g)
    (hsupp : ∀ w, h < |w| → g w = 0) :
    2 * |autocorr g u| ≤ ∫ w, g w ^ 2 := by
  have hcompact : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -h) (b := h)) fun w hw => hsupp w ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
    rcases hw with hw | hw
    · rw [abs_of_neg (by linarith : w < 0)]
      linarith
    · rw [abs_of_pos (by linarith : 0 < w)]
      exact hw
  have hsqCompact : HasCompactSupport (fun w => g w ^ 2) :=
    hcompact.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hsq : Integrable (fun w => g w ^ 2) :=
    (hcont.pow 2).integrable_of_hasCompactSupport hsqCompact
  have hcross : Integrable (fun w => g w * g (w + u)) :=
    (hcont.mul (hcont.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
      hcompact.mul_right
  have hneg : Integrable
      ((Set.Iio (0 : ℝ)).indicator (fun w => g w ^ 2)) :=
    hsq.indicator measurableSet_Iio
  have hnonneg : Integrable
      ((Set.Ici (0 : ℝ)).indicator (fun w => g w ^ 2)) :=
    hsq.indicator measurableSet_Ici
  have hnonnegShift : Integrable (fun w =>
      (Set.Ici (0 : ℝ)).indicator (fun t => g t ^ 2) (w + u)) := by
    simpa using hnonneg.comp_add_right u
  have hpoint : ∀ᵐ w : ℝ,
      2 * |g w * g (w + u)| ≤
        (Set.Iio (0 : ℝ)).indicator (fun t => g t ^ 2) w
          + (Set.Ici (0 : ℝ)).indicator (fun t => g t ^ 2) (w + u) := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with w hwzero
    by_cases hprod : g w * g (w + u) = 0
    · rw [hprod, abs_zero, mul_zero]
      exact add_nonneg
        (Set.indicator_apply_nonneg fun _ => sq_nonneg _)
        (Set.indicator_apply_nonneg fun _ => sq_nonneg _)
    · have hgw : g w ≠ 0 := (mul_ne_zero_iff.mp hprod).1
      have hgwu : g (w + u) ≠ 0 := (mul_ne_zero_iff.mp hprod).2
      have hwneg : w < 0 := by
        by_contra hn
        have hwpos : 0 < w := lt_of_le_of_ne (le_of_not_gt hn) hwzero.symm
        have houtside : h < |w + u| := by
          rw [abs_of_pos (by linarith : 0 < w + u)]
          linarith
        exact hgwu (hsupp (w + u) houtside)
      have hwunonneg : 0 ≤ w + u := by
        by_contra hn
        have hwuneg : w + u < 0 := lt_of_not_ge hn
        have hwneg' : w < 0 := by linarith
        have houtside : h < |w| := by
          rw [abs_of_neg hwneg']
          linarith
        exact hgw (hsupp w houtside)
      simp only [Set.mem_Iio, hwneg, Set.mem_Ici, hwunonneg, Set.indicator_of_mem]
      simpa only [abs_mul, sq_abs, mul_assoc] using
        (two_mul_le_add_sq |g w| |g (w + u)|)
  have hsplit :
      (∫ w,
          (Set.Iio (0 : ℝ)).indicator (fun t => g t ^ 2) w
            + (Set.Ici (0 : ℝ)).indicator (fun t => g t ^ 2) (w + u))
        = ∫ w, g w ^ 2 := by
    rw [integral_add hneg hnonnegShift,
      MeasureTheory.integral_add_right_eq_self
        ((Set.Ici (0 : ℝ)).indicator (fun t => g t ^ 2)) u,
      integral_indicator measurableSet_Iio, integral_indicator measurableSet_Ici,
      ← Set.compl_Iio, integral_add_compl measurableSet_Iio hsq]
  unfold autocorr
  calc
    2 * |∫ w, g w * g (w + u)|
        ≤ 2 * ∫ w, |g w * g (w + u)| :=
      mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)
    _ = ∫ w, 2 * |g w * g (w + u)| := by rw [integral_const_mul]
    _ ≤ ∫ w,
          (Set.Iio (0 : ℝ)).indicator (fun t => g t ^ 2) w
            + (Set.Ici (0 : ℝ)).indicator (fun t => g t ^ 2) (w + u) :=
      integral_mono_ae (hcross.abs.const_mul 2) (hneg.add hnonnegShift) hpoint
    _ = ∫ w, g w ^ 2 := hsplit

/-- The half-mass overlap bound specialized to a level-`x` window.  It applies
at the boundary `u = log x / 2` as well as above it. -/
theorem two_abs_autocorr_le_mass_of_halfWidth
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (u : ℝ) (hu : Real.log x / 2 ≤ u) :
    2 * |autocorr g u| ≤ ∫ w, g w ^ 2 := by
  exact two_abs_autocorr_le_mass_of_support
    (div_nonneg (Real.log_pos hx).le (by norm_num)) hu hg.smooth.continuous hg.support

/-- Each prime tooth whose logarithmic shift lies in the upper half of the
autocorrelation support receives the factor-two improvement. -/
theorem two_abs_tooth_le_mass_mul_weight_of_halfWidth
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (n : ℕ) (hn : Real.log x / 2 ≤ Real.log (n : ℝ)) :
    2 * |PinningLemma.tooth n g| ≤
      (Λ n / Real.sqrt (n : ℝ)) * (∫ w, g w ^ 2) := by
  have hw : 0 ≤ Λ n / Real.sqrt (n : ℝ) :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have hcorr := two_abs_autocorr_le_mass_of_halfWidth
    x hx g hg (Real.log (n : ℝ)) hn
  rw [PinningLemma.tooth, abs_mul, abs_of_nonneg hw]
  calc
    2 * (Λ n / Real.sqrt (n : ℝ) * |autocorr g (Real.log (n : ℝ))|)
        = (Λ n / Real.sqrt (n : ℝ)) *
            (2 * |autocorr g (Real.log (n : ℝ))|) := by ring
    _ ≤ (Λ n / Real.sqrt (n : ℝ)) * (∫ w, g w ^ 2) :=
      mul_le_mul_of_nonneg_left hcorr hw

/-- **Finite upper-half comb bound.**  The absolute prime-comb tail beginning
at `log n = log x / 2` is at most half its arithmetic weight times the window
mass.  The statement is doubled to avoid division and any sign assumption on
the mass. -/
theorem two_abs_tailPrimeComb_le_mass_mul_tailPrimeWeight
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    2 * |tailPrimeComb x g| ≤
      (∫ w, g w ^ 2) * tailPrimeWeight x := by
  let s := (Finset.Icc 1 ⌊x⌋₊).filter
    (fun n : ℕ => Real.log x / 2 ≤ Real.log (n : ℝ))
  have hterm : ∀ n ∈ s,
      2 * |PinningLemma.tooth n g| ≤
        (Λ n / Real.sqrt (n : ℝ)) * (∫ w, g w ^ 2) := by
    intro n hn
    have hnlog : Real.log x / 2 ≤ Real.log (n : ℝ) := (Finset.mem_filter.mp hn).2
    exact two_abs_tooth_le_mass_mul_weight_of_halfWidth x hx g hg n hnlog
  unfold tailPrimeComb tailPrimeWeight
  change 2 * |∑ n ∈ s, PinningLemma.tooth n g| ≤
    (∫ w, g w ^ 2) * ∑ n ∈ s, Λ n / Real.sqrt (n : ℝ)
  calc
    2 * |∑ n ∈ s, PinningLemma.tooth n g|
        ≤ 2 * ∑ n ∈ s, |PinningLemma.tooth n g| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ = ∑ n ∈ s, 2 * |PinningLemma.tooth n g| := by rw [Finset.mul_sum]
    _ ≤ ∑ n ∈ s,
          (Λ n / Real.sqrt (n : ℝ)) * (∫ w, g w ^ 2) :=
      Finset.sum_le_sum hterm
    _ = (∑ n ∈ s, Λ n / Real.sqrt (n : ℝ)) * (∫ w, g w ^ 2) :=
      by rw [Finset.sum_mul]
    _ = (∫ w, g w ^ 2) * ∑ n ∈ s, Λ n / Real.sqrt (n : ℝ) := mul_comm _ _

end

end RHClose.SupportOverlapBound
