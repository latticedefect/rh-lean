import Mathlib
import Theorems.Thm_ConnesGreen_digamma_re_vertical_minimum
set_option autoImplicit false
open Complex

theorem ConnesGreen.gammaBracket_zero_le (r : ℝ) : (Complex.digamma (1 / 4 : ℂ)).re - Real.log Real.pi ≤
      (Complex.digamma (1 / 4 + I * r / 2)).re - Real.log Real.pi := by sorry

