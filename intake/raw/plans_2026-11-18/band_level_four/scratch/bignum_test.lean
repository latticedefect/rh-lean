import Mathlib

set_option exponentiation.threshold 400 in
example : (2 : ℝ) * (2 * (9012 / 100 : ℝ) ^ (2 * 150) / ((2 * 150).factorial : ℝ)) ≤ 1 / 10 ^ 27 := by
  norm_num [Nat.factorial]

set_option exponentiation.threshold 400 in
example : (2 : ℝ) * (2 * (1 / 2 : ℝ) ^ (2 * 150) / ((2 * 150).factorial : ℝ)) ≤ 1 / 10 ^ 100 := by
  norm_num [Nat.factorial]
