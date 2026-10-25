import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# GoldenWeylPhotonSpinor -- the exact throat/ratio photon channels

The Pólya variance kernel has two Weyl branches at each endpoint.  Their
tensor product is a four-component real spinor.  In midpoint coordinates the
four components are precisely the two midpoint/product (`t`) and two
displacement/ratio (`u`) channels.  This file records only that exact algebra.  It does not claim
that the packing wave realizes the spinor or prove the Pólya gap.
-/

namespace RHClose.GoldenWeylPhotonSpinor

noncomputable section

/-- The norm square of a two-by-two tensor feature is the product of the two
endpoint norm squares. -/
theorem fourChannel_tensor_normSquare
    (amplitude xPlus xMinus yPlus yMinus : ℝ) :
    (amplitude * xPlus * yPlus) ^ 2 +
        (amplitude * xPlus * yMinus) ^ 2 +
        (amplitude * xMinus * yPlus) ^ 2 +
        (amplitude * xMinus * yMinus) ^ 2 =
      amplitude ^ 2 * (xPlus ^ 2 + xMinus ^ 2) *
        (yPlus ^ 2 + yMinus ^ 2) := by
  ring

/-- The `(+,+)` Weyl tensor component becomes the positive throat branch in
midpoint coordinates `x=t-u/2`, `y=t+u/2`. -/
theorem midpoint_plus_plus (t u : ℝ) :
    Real.exp ((t - u / 2) / 4) * Real.exp ((t + u / 2) / 4) =
      Real.exp (t / 2) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- The `(+,-)` Weyl tensor component is the negative half-ratio branch. -/
theorem midpoint_plus_minus (t u : ℝ) :
    Real.exp ((t - u / 2) / 4) * Real.exp (-(t + u / 2) / 4) =
      Real.exp (-u / 4) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- The `(-,+)` Weyl tensor component is the positive half-ratio branch. -/
theorem midpoint_minus_plus (t u : ℝ) :
    Real.exp (-(t - u / 2) / 4) * Real.exp ((t + u / 2) / 4) =
      Real.exp (u / 4) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- The `(-,-)` Weyl tensor component becomes the negative throat branch. -/
theorem midpoint_minus_minus (t u : ℝ) :
    Real.exp (-(t - u / 2) / 4) * Real.exp (-(t + u / 2) / 4) =
      Real.exp (-t / 2) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- Before rewriting exponential pairs as hyperbolic cosines, the four
midpoint channels split exactly into throat and half-ratio pairs. -/
theorem fourChannel_midpoint_split (amplitude t u : ℝ) :
    (amplitude * Real.exp (t / 2)) ^ 2 +
        (amplitude * Real.exp (-u / 4)) ^ 2 +
        (amplitude * Real.exp (u / 4)) ^ 2 +
        (amplitude * Real.exp (-t / 2)) ^ 2 =
      amplitude ^ 2 *
        (Real.exp t + Real.exp (-t) +
          Real.exp (u / 2) + Real.exp (-u / 2)) := by
  repeat' rw [mul_pow]
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    ← Real.exp_nat_mul]
  ring_nf

/-- The same four-channel norm is exactly the sum of the throat and ratio
hyperbolic weights occurring in the midpoint Pólya variance formula. -/
theorem fourChannel_midpoint_cosh (amplitude t u : ℝ) :
    (amplitude * Real.exp (t / 2)) ^ 2 +
        (amplitude * Real.exp (-u / 4)) ^ 2 +
        (amplitude * Real.exp (u / 4)) ^ 2 +
        (amplitude * Real.exp (-t / 2)) ^ 2 =
      2 * amplitude ^ 2 * (Real.cosh t + Real.cosh (u / 2)) := by
  rw [fourChannel_midpoint_split]
  rw [Real.cosh_eq, Real.cosh_eq]
  ring_nf

/-- With the positive-orientation normalization `1/sqrt 2`, the four-channel
norm is exactly the full midpoint variance weight, with no free scale. -/
theorem normalized_fourChannel_midpoint_cosh (base t u : ℝ) :
    (base / Real.sqrt 2 * Real.exp (t / 2)) ^ 2 +
        (base / Real.sqrt 2 * Real.exp (-u / 4)) ^ 2 +
        (base / Real.sqrt 2 * Real.exp (u / 4)) ^ 2 +
        (base / Real.sqrt 2 * Real.exp (-t / 2)) ^ 2 =
      base ^ 2 * (Real.cosh t + Real.cosh (u / 2)) := by
  rw [fourChannel_midpoint_cosh, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

#print axioms fourChannel_tensor_normSquare
#print axioms midpoint_plus_plus
#print axioms midpoint_plus_minus
#print axioms midpoint_minus_plus
#print axioms midpoint_minus_minus
#print axioms fourChannel_midpoint_split
#print axioms fourChannel_midpoint_cosh
#print axioms normalized_fourChannel_midpoint_cosh

end

end RHClose.GoldenWeylPhotonSpinor
