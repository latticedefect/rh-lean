import RHClose.PolyaProbability

/-!
# A continuum benchmark for the Pólya prime tail

This is an analytic benchmark only.  It does not identify the continuum
integral with the discrete prime sum.  The two translated copies of `Phi`
can be evaluated by changes of variables, and their normalized sum tends to
`1/8` at the positive end of the line.
-/

namespace RHClose.PolyaContinuousPrimeTail

open MeasureTheory Filter
open scoped Topology
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.PolyaCutoffMoments

/-- The unnormalized continuum numerator. -/
noncomputable def continuousPrimeNumerator (w : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ),
    Real.exp (u / 2) * (Phi (w - u) + Phi (w + u))

/-- The continuum tail benchmark normalized by the Pólya weight. -/
noncomputable def Qcont (w : ℝ) : ℝ :=
  continuousPrimeNumerator w / (4 * Real.cosh (w / 2))

private theorem expMinus_integrable :
    Integrable (fun v : ℝ => Real.exp (-v / 2) * Phi v) := by
  refine (polyaMellinIntegrable_holds (0 : ℂ)).norm.congr ?_
  filter_upwards with v
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    abs_of_nonneg (RHClose.PhiPositivity.phiNonneg_holds v)]
  simp [Complex.mul_re]
  ring_nf

private theorem expPlus_integrable :
    Integrable (fun v : ℝ => Real.exp (v / 2) * Phi v) := by
  refine (polyaMellinIntegrable_holds (1 : ℂ)).norm.congr ?_
  filter_upwards with v
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    abs_of_nonneg (RHClose.PhiPositivity.phiNonneg_holds v)]
  simp [Complex.mul_re]
  ring_nf

private theorem first_translated_integral (w : ℝ) :
    (∫ u in Set.Ioi (0 : ℝ), Real.exp (u / 2) * Phi (w - u)) =
      Real.exp (w / 2) *
        ∫ v in Set.Iic w, Real.exp (-v / 2) * Phi v := by
  rw [← setIntegral_congr_set (Iio_ae_eq_Iic : Set.Iio w =ᵐ[volume] Set.Iic w)]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio]
  let F : ℝ → ℝ := (Set.Iio w).indicator
    (fun v => Real.exp (-v / 2) * Phi v)
  have hinv := integral_sub_left_eq_self F volume w
  rw [← hinv, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  dsimp [F]
  have hmem : w - u < w ↔ 0 < u := by
    constructor <;> intro h <;> linarith
  simp only [Set.indicator_apply, Set.mem_Ioi, Set.mem_Iio]
  by_cases h0 : 0 < u
  · simp only [if_pos h0, if_pos (hmem.mpr h0)]
    have he : Real.exp (u / 2) =
        Real.exp (w / 2) * Real.exp (-(w - u) / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring_nf
    rw [he]
    ring_nf
  · simp only [if_neg h0, if_neg (fun h => h0 (hmem.mp h)), mul_zero]

private theorem second_translated_integral (w : ℝ) :
    (∫ u in Set.Ioi (0 : ℝ), Real.exp (u / 2) * Phi (w + u)) =
      Real.exp (-w / 2) *
        ∫ v in Set.Ioi w, Real.exp (v / 2) * Phi v := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  let F : ℝ → ℝ := (Set.Ioi w).indicator (fun v => Real.exp (v / 2) * Phi v)
  have hinv := integral_add_right_eq_self (μ := volume) F w
  rw [← hinv, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  dsimp [F]
  have hmem : w < u + w ↔ 0 < u := by
    constructor <;> intro h <;> linarith
  simp only [Set.indicator_apply, Set.mem_Ioi]
  by_cases h0 : 0 < u
  · simp only [if_pos h0, if_pos (hmem.mpr h0)]
    have he : Real.exp (u / 2) =
        Real.exp (-w / 2) * Real.exp ((u + w) / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring_nf
    rw [he, add_comm u w]
    ring_nf
  · simp only [if_neg h0, if_neg (fun h => h0 (hmem.mp h)), mul_zero]

private theorem first_integrableOn (w : ℝ) : IntegrableOn
    (fun u : ℝ => Real.exp (u / 2) * Phi (w - u)) (Set.Ioi 0) := by
  apply Integrable.integrableOn
  have h := (expMinus_integrable.comp_sub_left w).const_mul (Real.exp (w / 2))
  convert h using 1
  funext u
  have he : Real.exp (u / 2) =
      Real.exp (w / 2) * Real.exp (-(w - u) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring_nf
  rw [he]
  ring_nf

private theorem second_integrableOn (w : ℝ) : IntegrableOn
    (fun u : ℝ => Real.exp (u / 2) * Phi (w + u)) (Set.Ioi 0) := by
  apply Integrable.integrableOn
  have h := (expPlus_integrable.comp_add_right w).const_mul (Real.exp (-w / 2))
  convert h using 1
  funext u
  have he : Real.exp (u / 2) =
      Real.exp (-w / 2) * Real.exp ((u + w) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring_nf
  rw [he, add_comm u w]
  ring_nf

/-- The defining integrand is integrable on the positive half-line. -/
theorem continuousPrimeIntegrand_integrableOn (w : ℝ) :
    IntegrableOn (fun u : ℝ =>
      Real.exp (u / 2) * (Phi (w - u) + Phi (w + u))) (Set.Ioi 0) := by
  have hfirst : IntegrableOn
      (fun u : ℝ => Real.exp (u / 2) * Phi (w - u)) (Set.Ioi 0) := by
    exact first_integrableOn w
  have hsecond : IntegrableOn
      (fun u : ℝ => Real.exp (u / 2) * Phi (w + u)) (Set.Ioi 0) := by
    exact second_integrableOn w
  simpa only [mul_add] using hfirst.add hsecond

/-- Change-of-variables decomposition of the continuum numerator. -/
theorem continuousPrimeNumerator_eq (w : ℝ) :
    continuousPrimeNumerator w =
      Real.exp (w / 2) *
          (∫ v in Set.Iic w, Real.exp (-v / 2) * Phi v)
        + Real.exp (-w / 2) *
          (∫ v in Set.Ioi w, Real.exp (v / 2) * Phi v) := by
  rw [continuousPrimeNumerator]
  simp_rw [mul_add]
  rw [integral_add (first_integrableOn w) (second_integrableOn w),
    first_translated_integral, second_translated_integral]

private theorem expMinus_total :
    (∫ v : ℝ, Real.exp (-v / 2) * Phi v) = 1 / 4 := by
  have h := poleMoment_Phi
  change (∫ v : ℝ, Phi v * Real.exp (-v / 2)) = 1 / 4 at h
  simpa only [mul_comm] using h

private theorem lowerMoment_tendsto :
    Tendsto (fun w : ℝ =>
      ∫ v in Set.Iic w, Real.exp (-v / 2) * Phi v) atTop (𝓝 (1 / 4)) := by
  have h := tendsto_setIntegral_of_monotone
    (f := fun v : ℝ => Real.exp (-v / 2) * Phi v)
    (fun w : ℝ => measurableSet_Iic) (fun _ _ h => Set.Iic_subset_Iic.mpr h)
    (by simpa only [Set.iUnion_Iic, integrableOn_univ] using expMinus_integrable)
  simpa only [Set.iUnion_Iic, setIntegral_univ, expMinus_total] using h

private theorem upperMoment_tendsto :
    Tendsto (fun w : ℝ =>
      ∫ v in Set.Ioi w, Real.exp (v / 2) * Phi v) atTop (𝓝 0) := by
  have h := tendsto_setIntegral_of_antitone
    (f := fun v : ℝ => Real.exp (v / 2) * Phi v)
    (fun w : ℝ => measurableSet_Ioi) (fun _ _ h => Set.Ioi_subset_Ioi h)
    ⟨0, expPlus_integrable.integrableOn⟩
  have hinter : ⋂ w : ℝ, Set.Ioi w = ∅ := by
    ext x
    constructor
    · intro hx
      rw [Set.mem_iInter] at hx
      have := hx (x + 1)
      simp only [Set.mem_Ioi] at this
      linarith
    · intro hx
      simp only [Set.mem_empty_iff_false] at hx
  rw [hinter, setIntegral_empty] at h
  exact h

/-- The continuum benchmark tends to the exact constant `1/8`. -/
theorem Qcont_tendsto : Tendsto Qcont atTop (𝓝 (1 / 8 : ℝ)) := by
  have hexp : Tendsto (fun w : ℝ => Real.exp (-w)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hrepr : Qcont = fun w =>
      ((∫ v in Set.Iic w, Real.exp (-v / 2) * Phi v) +
          Real.exp (-w) * (∫ v in Set.Ioi w, Real.exp (v / 2) * Phi v)) /
        (2 * (1 + Real.exp (-w))) := by
    funext w
    rw [Qcont, continuousPrimeNumerator_eq, Real.cosh_eq]
    have hrel : Real.exp (-w / 2) = Real.exp (w / 2) * Real.exp (-w) := by
      rw [← Real.exp_add]
      congr 1
      ring_nf
    ring_nf at hrel ⊢
    rw [hrel]
    field_simp [Real.exp_ne_zero]
    ring_nf
  rw [hrepr]
  have hn := lowerMoment_tendsto.add (hexp.mul upperMoment_tendsto)
  have hd : Tendsto (fun w : ℝ => 2 * (1 + Real.exp (-w))) atTop (𝓝 2) :=
    by
      convert (tendsto_const_nhds.mul (tendsto_const_nhds.add hexp) :
        Tendsto (fun w : ℝ => (2 : ℝ) * (1 + Real.exp (-w))) atTop
          (𝓝 ((2 : ℝ) * (1 + 0)))) using 1
      norm_num
  have hquot := hn.div hd (by norm_num : (2 : ℝ) ≠ 0)
  norm_num at hquot ⊢
  exact hquot

#print axioms continuousPrimeNumerator
#print axioms Qcont
#print axioms continuousPrimeIntegrand_integrableOn
#print axioms continuousPrimeNumerator_eq
#print axioms Qcont_tendsto

end RHClose.PolyaContinuousPrimeTail
