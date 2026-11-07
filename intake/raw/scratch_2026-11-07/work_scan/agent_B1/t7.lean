import Mathlib
example (F : ℝ → ℝ) (a : ℝ) : ∫ w, F (w + a) = ∫ w, F w := MeasureTheory.integral_add_right_eq_self F a
