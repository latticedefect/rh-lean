/-
Backport for the Mathlib pin 0df444a (Lean v4.33.1): `Complex.norm_exp_mul_I` (used by
Sphere-Packing-Lean's `JacobiTheta/Basic.lean` and `QExpansion.lean`) is absent from this pin.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

namespace Complex

theorem norm_exp_mul_I (x : ℂ) : ‖exp (x * I)‖ = Real.exp (-x.im) := by
  simp [Complex.norm_exp]

end Complex
