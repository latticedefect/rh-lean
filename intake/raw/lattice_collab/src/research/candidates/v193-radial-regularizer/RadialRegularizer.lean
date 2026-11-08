import PhaseCutoff
import ScalarQuotientBounds
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The literal fixed-cutoff radial factor, uniformly controlled on actual ClockEuclidean. -/
noncomputable section
open scoped ContDiff
namespace DesertOctavian.V193

/-- Independent literal definition of the radial factor in the actual escape field. -/
def phaseRadialRegularizer (ε : ℝ) (v : ClockEuclidean) : ClockEuclidean :=
  phaseScalarQuotient (‖v‖ ^ 2 / ε ^ 2) • v

/-- Smoothness is actual, including the origin and both cutoff thresholds. -/
theorem phaseRadialRegularizer_contDiff (ε : ℝ) :
    ContDiff ℝ ∞ (phaseRadialRegularizer ε) :=
  (phaseScalarQuotient_contDiff.comp ((contDiff_norm_sq ℝ).div_const _)).smul contDiff_id

/-- The global value estimate uses the same unchanged scalar quotient. -/
theorem phaseRadialRegularizer_norm_le (ε : ℝ) (v : ClockEuclidean) :
    ‖phaseRadialRegularizer ε v‖ ≤ ‖v‖ := by
  rw [phaseRadialRegularizer, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (V192.phaseScalarQuotient_abs_le_one _) (norm_nonneg v)).trans_eq
    (one_mul _)

/-- Exact ambient derivative on every vector, with no nonzero assumption. -/
theorem phaseRadialRegularizer_fderiv_apply (ε : ℝ) (v w : ClockEuclidean) :
    fderiv ℝ (phaseRadialRegularizer ε) v w =
      phaseScalarQuotient (‖v‖ ^ 2 / ε ^ 2) • w +
        (2 / ε ^ 2 * deriv phaseScalarQuotient (‖v‖ ^ 2 / ε ^ 2) * inner ℝ v w) • v := by
  have hsq := (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have hr : HasFDerivAt (fun x : ClockEuclidean => ‖x‖ ^ 2 / ε ^ 2)
      ((ε ^ 2)⁻¹ • (2 • innerSL ℝ v)) v := by
    simpa only [div_eq_mul_inv] using hsq.mul_const ((ε ^ 2)⁻¹)
  have hg := (phaseScalarQuotient_contDiff.differentiable (by simp)
    (‖v‖ ^ 2 / ε ^ 2)).hasDerivAt
  have h := (hg.comp_hasFDerivAt v hr).smul (hasFDerivAt_id v)
  have he := congrArg (fun A : ClockEuclidean →L[ℝ] ClockEuclidean => A w) h.fderiv
  change (fderiv ℝ ((phaseScalarQuotient ∘
    fun x : ClockEuclidean => ‖x‖ ^ 2 / ε ^ 2) • id) v) w = _
  simpa [phaseRadialRegularizer, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using he

/-- A pointwise bound retaining the scalar weighted derivative exactly. -/
theorem phaseRadialRegularizer_fderiv_norm_le (ε : ℝ) (hε : 0 < ε)
    (v : ClockEuclidean) :
    ‖fderiv ℝ (phaseRadialRegularizer ε) v‖ ≤
      1 + 2 * |(‖v‖ ^ 2 / ε ^ 2) * deriv phaseScalarQuotient (‖v‖ ^ 2 / ε ^ 2)| := by
  let u := ‖v‖ ^ 2 / ε ^ 2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have heps : 0 ≤ 2 / ε ^ 2 := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [phaseRadialRegularizer_fderiv_apply]
  have hfirst : ‖phaseScalarQuotient u • w‖ ≤ ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_right
      (V192.phaseScalarQuotient_abs_le_one u) (norm_nonneg w)
  have hsecond : ‖(2 / ε ^ 2 * deriv phaseScalarQuotient u * inner ℝ v w) • v‖ ≤
      (2 * |u * deriv phaseScalarQuotient u|) * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg heps]
    calc
      (2 / ε ^ 2 * |deriv phaseScalarQuotient u| * |inner ℝ v w|) * ‖v‖ ≤
          (2 / ε ^ 2 * |deriv phaseScalarQuotient u| * (‖v‖ * ‖w‖)) * ‖v‖ := by
        gcongr
        exact abs_real_inner_le_norm v w
      _ = (2 * |u * deriv phaseScalarQuotient u|) * ‖w‖ := by
        rw [abs_mul, abs_of_nonneg hu]
        dsimp [u]
        ring
  calc
    _ ≤ ‖phaseScalarQuotient u • w‖ +
        ‖(2 / ε ^ 2 * deriv phaseScalarQuotient u * inner ℝ v w) • v‖ := norm_add_le _ _
    _ ≤ ‖w‖ + (2 * |u * deriv phaseScalarQuotient u|) * ‖w‖ := add_le_add hfirst hsecond
    _ = _ := by dsimp [u]; ring

/-- One positive bound precedes all positive scales and all vectors, including zero. -/
theorem phaseRadialRegularizer_uniform_derivative_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∀ v : ClockEuclidean,
      ‖fderiv ℝ (phaseRadialRegularizer ε) v‖ ≤ K := by
  obtain ⟨B, hB, hbound⟩ := V192.phaseScalarQuotient_weighted_deriv_bounded
  refine ⟨1 + 2 * B, by positivity, fun ε hε v => ?_⟩
  exact (phaseRadialRegularizer_fderiv_norm_le ε hε v).trans
    (by have := hbound (‖v‖ ^ 2 / ε ^ 2); linarith)

end DesertOctavian.V193
