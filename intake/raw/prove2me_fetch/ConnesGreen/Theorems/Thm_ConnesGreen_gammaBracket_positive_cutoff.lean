import Mathlib
import Theorems.Thm_ConnesGreen_digamma_stirling_log_abs
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex

theorem ConnesGreen.gammaBracket_positive_cutoff :
    1 ≤ (Complex.digamma (1 / 4 + I * ((2 * Real.exp (6 + |Real.log Real.pi|) : ℝ) : ℂ) / 2)).re - Real.log Real.pi := by sorry

