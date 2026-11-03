import Mathlib
import Vendor.P2M.Theorems.Thm_Zeta23_StirlingVert_re_digamma_stirling
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_digamma_stirling_log_abs
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex

theorem ConnesGreen.digamma_stirling_log_abs {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {t : ℝ} (ht : 1 / 2 ≤ |t|) :
    |(Complex.digamma ((a : ℂ) + Complex.I * t)).re - Real.log (abs t)| ≤ 5 / t ^ 2 := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_digamma_stirling_log_abs.solution

