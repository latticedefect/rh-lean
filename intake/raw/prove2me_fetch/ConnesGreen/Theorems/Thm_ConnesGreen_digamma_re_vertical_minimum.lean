import Mathlib
import Theorems.Thm_Zeta23_DigammaSeries_hasSum_digamma_series
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex

theorem ConnesGreen.digamma_re_vertical_minimum (a : ℝ) (ha : 0 < a) (ha1 : a < 1) (r : ℝ) :
    (Complex.digamma (a : ℂ)).re ≤ (Complex.digamma ((a : ℂ) + I * r)).re := by sorry

