import RHClose.PolyaProbability

/-!
Variance as a double integral of the squared difference.

For a probability measure `mu` and `f` in `L²`,

    ∫∫ (f w - f w')² dmu dmu  =  2 (∫ f²) - 2 (∫ f)²  =  2 · variance f mu,

so `variance f mu = (1/2) ∫∫ (f w - f w')²`. No Fubini is needed: the inner
integral is computed first by linearity, using `mu univ = 1`.

This puts the variance in the SAME shape as the Pólya weighted energy, which
is already a double integral of `(f w - f w')²` against a jump kernel.

This file proves the identity only. It compares nothing to the energy and
proves no gap.
-/

namespace RHClose.Verification.VarianceDoubleIntegral

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The inner integral of the squared difference. -/
theorem inner_integral_sub_sq {mu : Measure Ω} [IsProbabilityMeasure mu]
    {f : Ω → ℝ} (hf : MemLp f 2 mu) (w : Ω) :
    (∫ w', (f w - f w') ^ 2 ∂mu) =
      f w ^ 2 - 2 * f w * (∫ w', f w' ∂mu) + (∫ w', f w' ^ 2 ∂mu) := by
  have hint : Integrable f mu := hf.integrable one_le_two
  have hsq : Integrable (fun w' => f w' ^ 2) mu := hf.integrable_sq
  have h1 : Integrable (fun w' => 2 * f w * f w') mu := hint.const_mul _
  calc (∫ w', (f w - f w') ^ 2 ∂mu)
      = ∫ w', ((f w ^ 2 - 2 * f w * f w') + f w' ^ 2) ∂mu :=
        integral_congr_ae (Filter.Eventually.of_forall (fun w' => by ring))
    _ = (∫ w', (f w ^ 2 - 2 * f w * f w') ∂mu) + ∫ w', f w' ^ 2 ∂mu :=
        integral_add ((integrable_const _).sub h1) hsq
    _ = ((∫ _w', (f w ^ 2 : ℝ) ∂mu) - ∫ w', 2 * f w * f w' ∂mu)
          + ∫ w', f w' ^ 2 ∂mu := by
        rw [integral_sub (integrable_const _) h1]
    _ = f w ^ 2 - 2 * f w * (∫ w', f w' ∂mu) + (∫ w', f w' ^ 2 ∂mu) := by
        rw [integral_const, integral_const_mul]; simp

/-- **The double integral of the squared difference is twice the variance.** -/
theorem double_integral_sub_sq {mu : Measure Ω} [IsProbabilityMeasure mu]
    {f : Ω → ℝ} (hf : MemLp f 2 mu) :
    (∫ w, ∫ w', (f w - f w') ^ 2 ∂mu ∂mu) = 2 * variance f mu := by
  have hint : Integrable f mu := hf.integrable one_le_two
  have hsq : Integrable (fun w => f w ^ 2) mu := hf.integrable_sq
  have h2 : Integrable (fun w => 2 * f w * (∫ w', f w' ∂mu)) mu :=
    (hint.const_mul 2).mul_const _
  calc (∫ w, ∫ w', (f w - f w') ^ 2 ∂mu ∂mu)
      = ∫ w, ((f w ^ 2 - 2 * f w * (∫ w', f w' ∂mu)) + ∫ w', f w' ^ 2 ∂mu) ∂mu :=
        integral_congr_ae (Filter.Eventually.of_forall (inner_integral_sub_sq hf))
    _ = (∫ w, (f w ^ 2 - 2 * f w * (∫ w', f w' ∂mu)) ∂mu)
          + ∫ _w, (∫ w', f w' ^ 2 ∂mu) ∂mu :=
        integral_add (hsq.sub h2) (integrable_const _)
    _ = ((∫ w, f w ^ 2 ∂mu) - ∫ w, 2 * f w * (∫ w', f w' ∂mu) ∂mu)
          + ∫ _w, (∫ w', f w' ^ 2 ∂mu) ∂mu := by
        rw [integral_sub hsq h2]
    _ = 2 * variance f mu := by
        rw [integral_mul_const, integral_const_mul, integral_const,
          variance_eq_sub hf]
        simp
        ring

/-- **Variance is half the double integral.** -/
theorem variance_eq_half_double_integral {mu : Measure Ω} [IsProbabilityMeasure mu]
    {f : Ω → ℝ} (hf : MemLp f 2 mu) :
    variance f mu = (1 / 2 : ℝ) * ∫ w, ∫ w', (f w - f w') ^ 2 ∂mu ∂mu := by
  rw [double_integral_sub_sq hf]; ring

end RHClose.Verification.VarianceDoubleIntegral

#print axioms RHClose.Verification.VarianceDoubleIntegral.double_integral_sub_sq
#print axioms RHClose.Verification.VarianceDoubleIntegral.variance_eq_half_double_integral
