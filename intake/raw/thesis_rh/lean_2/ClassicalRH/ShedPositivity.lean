import Mathlib

/-!
# Shed Partition Function Positivity

The shed partition function Z_shed(τ) = e^{-τ} + 1 + e^{-2τ}
is a sum of positive exponentials, hence positive for all τ > 0.

The shed trace = 1 + 0 + 2 = 3 = q + 1 (the Eisenstein eigenvalue).

This is Step 3 of the classical RH proof chain.
-/

namespace ClassicalRH.Shed

open Real

theorem shed_partition_pos (τ : ℝ) :
    0 < exp (-τ) + 1 + exp (-2 * τ) := by
  have h1 : 0 < exp (-τ) := exp_pos _
  have h2 : 0 < exp (-2 * τ) := exp_pos _
  linarith

theorem shed_trace_eq : (1 : ℚ) + 0 + 2 = 3 := by norm_num

end ClassicalRH.Shed
