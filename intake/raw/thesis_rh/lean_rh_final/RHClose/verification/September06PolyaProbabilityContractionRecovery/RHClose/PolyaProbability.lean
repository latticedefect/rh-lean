import RHClose.PolyaWeightedIdentity
import RHClose.PolyaCutoffMoments
import RiemannHypothesis.WindowL2
import Mathlib.Probability.Moments.Variance

/-!
# The normalized Pólya probability measure

The positive density `4 * cosh (w / 2) * Phi w` has total mass one.  This
module packages it as an actual probability measure and identifies its first
two moments, and hence its variance, with the pole correction occurring in
the weighted Pólya identity.
-/

namespace RHClose.PolyaProbability

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory
open RiemannHypothesis RiemannHypothesis.ExplicitFormulaWindows
open RiemannHypothesis.PolyaKernel RiemannHypothesis.Xi
open RHClose.PolyaWeightedIdentity RHClose.PolyaCutoffMoments

/-- The real density of the normalized Pólya measure. -/
noncomputable def polyaDensity (w : ℝ) : ℝ :=
  4 * Real.cosh (w / 2) * Phi w

/-- The probability measure with density `4 cosh(w/2) Phi(w)` relative to
Lebesgue measure. -/
noncomputable def polyaMeasure : Measure ℝ :=
  volume.withDensity (fun w => ENNReal.ofReal (polyaDensity w))

theorem polyaDensity_nonneg (w : ℝ) : 0 ≤ polyaDensity w := by
  exact mul_nonneg (mul_nonneg (by norm_num) (Real.cosh_pos _).le)
    (RHClose.PhiPositivity.phiNonneg_holds w)

theorem polyaDensity_continuous : Continuous polyaDensity := by
  unfold polyaDensity
  exact (continuous_const.mul (Real.continuous_cosh.comp
    (continuous_id.div_const 2))).mul polya_smooth.continuous

private theorem polya_exp_integrable (s : ℂ) :
    Integrable (fun w : ℝ => Phi w * Real.exp ((s.re - 1 / 2) * w)) := by
  refine (polyaMellinIntegrable_holds s).norm.congr ?_
  filter_upwards with w
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  rw [abs_of_nonneg (RHClose.PhiPositivity.phiNonneg_holds w)]
  simp [Complex.mul_re]

private theorem integral_Phi_exp_neg_half :
    (∫ w : ℝ, Phi w * Real.exp (-w / 2)) = 1 / 4 := by
  exact poleMoment_Phi

private theorem integral_Phi_exp_pos_half :
    (∫ w : ℝ, Phi w * Real.exp (w / 2)) = 1 / 4 := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding
    (fun w : ℝ => Phi w * Real.exp (-w / 2))
  have heq : (∫ w : ℝ, Phi w * Real.exp (w / 2)) =
      ∫ w : ℝ, Phi w * Real.exp (-w / 2) := by
    rw [← h]
    apply integral_congr_ae
    filter_upwards with w
    rw [polya_even]
    congr 2
    ring_nf
  rw [heq, integral_Phi_exp_neg_half]

theorem polyaDensity_integrable : Integrable polyaDensity := by
  have hm := polya_exp_integrable (0 : ℂ)
  have hp := polya_exp_integrable (1 : ℂ)
  have hm' : Integrable (fun w : ℝ => Phi w * Real.exp (-w / 2)) := by
    convert hm using 1
    funext w
    congr 2
    norm_num
    ring_nf
  have hp' : Integrable (fun w : ℝ => Phi w * Real.exp (w / 2)) := by
    convert hp using 1
    funext w
    congr 2
    norm_num
    ring_nf
  have hadd := (hp'.add hm').const_mul 2
  convert hadd using 1
  funext w
  simp only [Pi.add_apply]
  rw [polyaDensity, Real.cosh_eq]
  ring_nf

theorem integral_polyaDensity : (∫ w : ℝ, polyaDensity w) = 1 := by
  have hm := polya_exp_integrable (0 : ℂ)
  have hp := polya_exp_integrable (1 : ℂ)
  have hm' : Integrable (fun w : ℝ => Phi w * Real.exp (-w / 2)) := by
    convert hm using 1
    funext w
    congr 2
    norm_num
    ring_nf
  have hp' : Integrable (fun w : ℝ => Phi w * Real.exp (w / 2)) := by
    convert hp using 1
    funext w
    congr 2
    norm_num
    ring_nf
  rw [show polyaDensity = fun w =>
      2 * (Phi w * Real.exp (w / 2) + Phi w * Real.exp (-w / 2)) by
    funext w
    rw [polyaDensity, Real.cosh_eq]
    ring_nf]
  rw [integral_const_mul, integral_add hp' hm', integral_Phi_exp_pos_half,
    integral_Phi_exp_neg_half]
  norm_num

theorem polyaMeasure_univ : polyaMeasure Set.univ = 1 := by
  rw [polyaMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal polyaDensity_integrable
    (Eventually.of_forall polyaDensity_nonneg), integral_polyaDensity]
  norm_num

noncomputable instance polyaMeasure_isProbabilityMeasure :
    IsProbabilityMeasure polyaMeasure :=
  ⟨polyaMeasure_univ⟩

private theorem integral_exp_pos_eq_neg_of_even {g : ℝ → ℝ}
    (hgeven : Function.Even g) :
    (∫ w : ℝ, g w * Real.exp (w / 2)) =
      ∫ w : ℝ, g w * Real.exp (-w / 2) := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding
    (fun w : ℝ => g w * Real.exp (-w / 2))
  rw [← h]
  apply integral_congr_ae
  filter_upwards with w
  rw [hgeven w]
  congr 2
  ring_nf

private theorem window_factor_integrable {x : ℝ} {f : ℝ → ℝ}
    (hf : IsWindow x f) : Integrable (fun w => Phi w * f w * Real.exp (-w / 2)) := by
  have hcont : Continuous (fun w => Phi w * f w * Real.exp (-w / 2)) := by
    exact (polya_smooth.continuous.mul hf.smooth.continuous).mul
      (Real.continuous_exp.comp (by fun_prop))
  exact hcont.integrable_of_hasCompactSupport
    ((RiemannHypothesis.WindowL2.window_hasCompactSupport hf).mul_left.mul_right)

/-- Expectation under the Pólya measure is four times the pole moment for an
even compact window. -/
theorem integral_polyaMeasure_eq_four_poleMoment {x : ℝ} {f : ℝ → ℝ}
    (hf : IsWindow x f) :
    (∫ w : ℝ, f w ∂polyaMeasure) =
      4 * poleMoment (fun w => Phi w * f w) := by
  rw [polyaMeasure, integral_withDensity_eq_integral_toReal_smul]
  · simp only [ENNReal.toReal_ofReal (polyaDensity_nonneg _), smul_eq_mul]
    let g : ℝ → ℝ := fun w => Phi w * f w
    have hgint : Integrable (fun w => g w * Real.exp (-w / 2)) :=
      window_factor_integrable hf
    have hgplus : Integrable (fun w => g w * Real.exp (w / 2)) := by
      have hcont : Continuous (fun w => g w * Real.exp (w / 2)) := by
        dsimp [g]
        exact (polya_smooth.continuous.mul hf.smooth.continuous).mul
          (Real.continuous_exp.comp (by fun_prop))
      exact hcont.integrable_of_hasCompactSupport
        ((RiemannHypothesis.WindowL2.window_hasCompactSupport hf).mul_left.mul_right)
    have heq := integral_exp_pos_eq_neg_of_even (g := g)
      (fun w => by
        change Phi (-w) * f (-w) = Phi w * f w
        rw [polya_even, hf.even])
    change (∫ w : ℝ, polyaDensity w * f w) = _
    rw [show (fun w => polyaDensity w * f w) = fun w =>
        2 * (g w * Real.exp (w / 2) + g w * Real.exp (-w / 2)) by
      funext w
      rw [polyaDensity, Real.cosh_eq]
      dsimp [g]
      ring_nf]
    rw [integral_const_mul, integral_add hgplus hgint, heq]
    unfold poleMoment g
    ring_nf
  · exact ENNReal.measurable_ofReal.comp polyaDensity_continuous.measurable
  · exact Eventually.of_forall fun w => ENNReal.ofReal_lt_top

/-- Every smooth compact window belongs to `L²` of the normalized Pólya
measure. -/
theorem window_memLp_polyaMeasure {x : ℝ} {f : ℝ → ℝ}
    (hf : IsWindow x f) : MemLp f 2 polyaMeasure := by
  obtain ⟨C, hC⟩ := hf.smooth.continuous.bounded_above_of_compact_support
    (RiemannHypothesis.WindowL2.window_hasCompactSupport hf)
  exact MemLp.of_bound hf.smooth.continuous.aestronglyMeasurable C
    (Eventually.of_forall hC)

/-- Every smooth compact window is integrable under the normalized Pólya
measure. -/
theorem window_integrable_polyaMeasure {x : ℝ} {f : ℝ → ℝ}
    (hf : IsWindow x f) : Integrable f polyaMeasure :=
  (window_memLp_polyaMeasure hf).integrable one_le_two

/-- The variance of a window under the actual normalized Pólya measure is
exactly the correction term in the weighted identity. -/
theorem variance_eq_polyaVarianceCorrection {x : ℝ} {f : ℝ → ℝ}
    (hf : IsWindow x f) :
    ProbabilityTheory.variance f polyaMeasure = polyaVarianceCorrection f := by
  rw [ProbabilityTheory.variance_eq_sub (window_memLp_polyaMeasure hf)]
  rw [integral_polyaMeasure_eq_four_poleMoment hf]
  have hfsq : IsWindow x (fun w => f w ^ 2) := by
    constructor
    · exact hf.smooth.pow 2
    · intro w
      rw [hf.even]
    · intro w hw
      rw [hf.support w hw]
      norm_num
  change (∫ w : ℝ, f w ^ 2 ∂polyaMeasure) -
      (4 * poleMoment (fun w => Phi w * f w)) ^ 2 = _
  rw [integral_polyaMeasure_eq_four_poleMoment hfsq]
  unfold polyaVarianceCorrection
  ring_nf

#print axioms polyaDensity
#print axioms polyaMeasure
#print axioms polyaDensity_nonneg
#print axioms polyaDensity_continuous
#print axioms polyaDensity_integrable
#print axioms integral_polyaDensity
#print axioms polyaMeasure_univ
#print axioms polyaMeasure_isProbabilityMeasure
#print axioms integral_polyaMeasure_eq_four_poleMoment
#print axioms window_memLp_polyaMeasure
#print axioms window_integrable_polyaMeasure
#print axioms variance_eq_polyaVarianceCorrection

end RHClose.PolyaProbability
