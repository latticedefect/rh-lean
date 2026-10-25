import RHClose.PolyaMovingWeight
import RHClose.PolyaMovingIntegral
import RHClose.PolyaPrimeAbelBound

/-!
# The actual finite moving prime sum

The compact profile is fixed before the base point tends to infinity.
The prime interval moves exponentially with the base point. The quantitative
PNT is discharged through the accepted uniform Abel bound; no estimate for
this moving weight is assumed. This module does not assert a spectral gap.
-/

namespace RHClose.PolyaMovingPrime

open MeasureTheory Filter Set
open scoped ArithmeticFunction BigOperators Topology
open RHClose.PolyaMovingWeight RHClose.PolyaMovingIntegral
open RHClose.PolyaPrimeAbel RHClose.PolyaPrimeAbelBound

/-- Normalized finite von Mangoldt sum over the moving support interval. -/
noncomputable def movingPrimeSum (R : ℝ) (F : ℝ → ℝ) (w : ℝ) : ℝ :=
  Real.exp (-w / 2) *
    ∑ n ∈ Finset.Ioc ⌊Real.exp (w - R)⌋₊ ⌊Real.exp (w + R)⌋₊,
      movingWeight w F n * (ArithmeticFunction.vonMangoldt n : ℝ)

/-- The compact profile's pole moment. -/
noncomputable def compactPoleMoment (R : ℝ) (F : ℝ → ℝ) : ℝ :=
  ∫ v in Set.Ioc (-R) R, Real.exp (-v / 2) * F v

/-- The fixed-profile constant in the quantitative error estimate. -/
noncomputable def compactDerivativeMoment (R : ℝ) (F : ℝ → ℝ) : ℝ :=
  ∫ v in Set.Ioc (-R) R, Real.exp (-v / 2) * |F v / 2 + deriv F v|

private theorem movingWeight_integral_eq {R w : ℝ} (hR : 0 ≤ R)
    {F : ℝ → ℝ} (hF : Continuous F) :
    Real.exp (-w / 2) *
      (∫ x in Set.Ioc (Real.exp (w - R)) (Real.exp (w + R)), movingWeight w F x) =
      compactPoleMoment R F := by
  have hI :
      (∫ x in Set.Ioc (Real.exp (w - R)) (Real.exp (w + R)), movingWeight w F x) =
        ∫ x in Set.Ioc (Real.exp (w - R)) (Real.exp (w + R)),
          Real.exp (-Real.log x / 2) * F (w - Real.log x) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    exact movingWeight_of_pos w F (lt_trans (Real.exp_pos _) hx.1)
  rw [hI]
  exact movingPoleIntegral_eq hR hF

private theorem movingWeight_derivative_integral_eq {R w : ℝ} (hR : 0 ≤ R)
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    Real.exp (-w / 2) *
      (∫ x in Set.Ioc (Real.exp (w - R)) (Real.exp (w + R)),
        x * |deriv (movingWeight w F) x|) = compactDerivativeMoment R F := by
  have hI :
      (∫ x in Set.Ioc (Real.exp (w - R)) (Real.exp (w + R)),
        x * |deriv (movingWeight w F) x|) =
      ∫ x in Set.Ioc (Real.exp (w - R)) (Real.exp (w + R)),
        Real.exp (-Real.log x / 2) *
          |F (w - Real.log x) / 2 + deriv F (w - Real.log x)| := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    have hx0 : 0 < x := lt_trans (Real.exp_pos _) hx.1
    change x * |deriv (movingWeight w F) x| =
      Real.exp (-Real.log x / 2) *
        |F (w - Real.log x) / 2 + deriv F (w - Real.log x)|
    rw [deriv_movingWeight_of_pos w hF hx0, abs_mul, abs_neg,
      abs_of_pos (div_pos (Real.exp_pos _) hx0)]
    field_simp
  rw [hI]
  exact movingDerivativeWeightIntegral_eq hR hF

/-- The exact compact moving-weight error is bounded by a fixed derivative
moment times `C/(w-R)^2`, using the actual quantitative PNT. -/
theorem exists_movingPrimeSum_error_bound {R : ℝ} (hR : 0 ≤ R)
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hFsupp : Function.support F ⊆ Set.Icc (-R) R)
    (hFlo : F (-R) = 0) (hFhi : F R = 0) :
    ∃ C > 0, ∃ W > R, ∀ w ≥ W,
      |movingPrimeSum R F w - compactPoleMoment R F| ≤
        C / (w - R) ^ 2 * compactDerivativeMoment R F := by
  obtain ⟨C, hC, A, hA, hbound⟩ := exists_uniform_primeAbelDiscrepancy_bound
  refine ⟨C, hC, R + Real.log A, ?_, ?_⟩
  · linarith [Real.log_pos hA]
  intro w hw
  have hA0 : 0 < A := lt_trans zero_lt_one hA
  have haA : A ≤ Real.exp (w - R) := by
    rw [← Real.exp_log hA0]
    apply Real.exp_le_exp.mpr
    linarith
  have hab : Real.exp (w - R) ≤ Real.exp (w + R) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hb := hbound (Real.exp (w - R)) haA (Real.exp (w + R)) hab
    (movingWeight w F) (movingWeight_contDiff_one w R hF hFsupp)
    (movingWeight_lower_endpoint w R F hFhi)
    (movingWeight_upper_endpoint w R F hFlo)
  have hmain := movingWeight_integral_eq (w := w) hR hF.continuous
  have hderiv := movingWeight_derivative_integral_eq (w := w) hR hF
  calc
    |movingPrimeSum R F w - compactPoleMoment R F| =
        |Real.exp (-w / 2) * primeAbelDiscrepancy (movingWeight w F)
          (Real.exp (w - R)) (Real.exp (w + R))| := by
      rw [← hmain]
      unfold movingPrimeSum primeAbelDiscrepancy
      congr 1
      ring
    _ = Real.exp (-w / 2) * |primeAbelDiscrepancy (movingWeight w F)
          (Real.exp (w - R)) (Real.exp (w + R))| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp (-w / 2) *
        (C / Real.log (Real.exp (w - R)) ^ 2 *
          ∫ x in Set.Ioc (Real.exp (w - R)) (Real.exp (w + R)),
            x * |deriv (movingWeight w F) x|) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = C / (w - R) ^ 2 * compactDerivativeMoment R F := by
      rw [Real.log_exp, ← hderiv]
      ring

/-- For one fixed compact C1 profile, the normalized finite prime sum tends
to its pole moment. The finite interval grows with `w`. -/
theorem movingPrimeSum_tendsto {R : ℝ} (hR : 0 ≤ R)
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hFsupp : Function.support F ⊆ Set.Icc (-R) R)
    (hFlo : F (-R) = 0) (hFhi : F R = 0) :
    Tendsto (movingPrimeSum R F) atTop (𝓝 (compactPoleMoment R F)) := by
  obtain ⟨C, _, W, _, hbound⟩ :=
    exists_movingPrimeSum_error_bound hR hF hFsupp hFlo hFhi
  have hw : Tendsto (fun w : ℝ => w - R) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-R) tendsto_id
  have hpow : Tendsto (fun w : ℝ => (w - R) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hw
  have hmajor : Tendsto
      (fun w : ℝ => C / (w - R) ^ 2 * compactDerivativeMoment R F) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop hpow).mul_const (compactDerivativeMoment R F)
  have habs : Tendsto
      (fun w => |movingPrimeSum R F w - compactPoleMoment R F|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun w => abs_nonneg _) ?_ hmajor
    filter_upwards [eventually_ge_atTop W] with w hw
    exact hbound w hw
  have hdiff := (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  simpa using hdiff.add_const (compactPoleMoment R F)

#print axioms movingPrimeSum
#print axioms compactPoleMoment
#print axioms compactDerivativeMoment
#print axioms exists_movingPrimeSum_error_bound
#print axioms movingPrimeSum_tendsto

end RHClose.PolyaMovingPrime
