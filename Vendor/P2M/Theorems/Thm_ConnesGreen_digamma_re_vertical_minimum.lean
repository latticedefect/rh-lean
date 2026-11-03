import Mathlib
import Vendor.P2M.Theorems.Thm_Zeta23_DigammaSeries_hasSum_digamma_series
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_digamma_re_vertical_minimum
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex

theorem ConnesGreen.digamma_re_vertical_minimum (a : ℝ) (ha : 0 < a) (ha1 : a < 1) (r : ℝ) :
    (Complex.digamma (a : ℂ)).re ≤ (Complex.digamma ((a : ℂ) + I * r)).re := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_digamma_re_vertical_minimum.solution

