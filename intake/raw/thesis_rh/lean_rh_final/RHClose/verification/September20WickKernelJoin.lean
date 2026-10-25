import RHClose.GoldenWeylVarianceDensity
import RHClose.ConjugateEndpointWave
import RHClose.PolyaKernelComparisonObstruction

/-!
Verification of the scalar Wick join, not a new RH route or energy estimate.
The sum-log and difference-log cosines meet the existing Weyl density exactly.
The second check records why continuing an individual positive phase Gram
does not by itself continue a positive quadratic form.
-/

namespace RHClose.Verification.WickKernelJoin

open RHClose.GoldenWeylVarianceDensity

noncomputable section

def wickPairWeight (x y : ℝ) : ℝ :=
  (Complex.cos ((((x + y) / 2 : ℝ) : ℂ) * Complex.I) +
    Complex.cos ((((x - y) / 2 : ℝ) : ℂ) * Complex.I)).re

theorem wickPairWeight_eq (x y : ℝ) :
    wickPairWeight x y =
      Real.cosh ((x + y) / 2) + Real.cosh ((x - y) / 2) := by
  simp only [wickPairWeight, Complex.add_re, Complex.cos_mul_I,
    Complex.cosh_ofReal_re]

/-- The exact coefficient join, using the previously proved Weyl identity. -/
theorem wickPairWeight_matches_endpointDensity (phi : ℝ → ℝ) (x y : ℝ) :
    endpointDensity phi x * endpointDensity phi y / 8 =
      phi x * phi y * wickPairWeight x y := by
  have h := endpointDensity_midpoint_product phi ((x + y) / 2) (y - x)
  have hx : (x + y) / 2 - (y - x) / 2 = x := by ring
  have hy : (x + y) / 2 + (y - x) / 2 = y := by ring
  have hdiff : Real.cosh ((y - x) / 2) = Real.cosh ((x - y) / 2) := by
    rw [show (y - x) / 2 = -((x - y) / 2) by ring, Real.cosh_neg]
  simpa only [hx, hy, hdiff, wickPairWeight_eq] using h

theorem wickPairWeight_eq_two_cosh (x y : ℝ) :
    wickPairWeight x y = 2 * Real.cosh (x / 2) * Real.cosh (y / 2) := by
  have h := two_mul_cosh_midpoint_product ((x + y) / 2) (x - y)
  have hy : ((x + y) / 2 - (x - y) / 2) / 2 = y / 2 := by ring
  have hx : ((x + y) / 2 + (x - y) / 2) / 2 = x / 2 := by ring
  rw [hy, hx] at h
  rw [wickPairWeight_eq, ← h]
  ring

/-- Keeping both channels gives an exact positive rank-one Gram. This
positivity concerns the doubled scalar kernel, not the Weil residual. -/
theorem doubled_wick_gram_eq_square {ι : Type*} (s : Finset ι)
    (c x : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, c i * c j * wickPairWeight (x i) (x j)) =
      2 * (∑ i ∈ s, c i * Real.cosh (x i / 2)) ^ 2 := by
  simp_rw [wickPairWeight_eq_two_cosh]
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem doubled_wick_gram_nonneg {ι : Type*} (s : Finset ι)
    (c x : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * wickPairWeight (x i) (x j) := by
  rw [doubled_wick_gram_eq_square]
  exact mul_nonneg (by norm_num) (sq_nonneg _)

/-- The Wick-continued difference kernel on x=0,y=2 log 2 has Gram
matrix [[1,5/4],[5/4,1]]. Its quadratic form on (1,-1) is negative.
This does not refute positivity of the doubled full expression. -/
theorem wick_difference_gram_negative :
    (1 : ℝ) + 1 - 2 * Real.cosh (Real.log 2) = -(1 / 2 : ℝ) := by
  rw [RHClose.PolyaKernelComparisonObstruction.cosh_logTwo]
  norm_num

end

end RHClose.Verification.WickKernelJoin

#print axioms RHClose.Verification.WickKernelJoin.wickPairWeight_eq
#print axioms RHClose.Verification.WickKernelJoin.wickPairWeight_matches_endpointDensity
#print axioms RHClose.Verification.WickKernelJoin.wickPairWeight_eq_two_cosh
#print axioms RHClose.Verification.WickKernelJoin.doubled_wick_gram_eq_square
#print axioms RHClose.Verification.WickKernelJoin.doubled_wick_gram_nonneg
#print axioms RHClose.Verification.WickKernelJoin.wick_difference_gram_negative
