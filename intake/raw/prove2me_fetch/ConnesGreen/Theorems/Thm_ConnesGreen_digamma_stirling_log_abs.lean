import Mathlib
import Theorems.Thm_Zeta23_StirlingVert_re_digamma_stirling
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex

theorem ConnesGreen.digamma_stirling_log_abs {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {t : ℝ} (ht : 1 / 2 ≤ |t|) :
    |(Complex.digamma ((a : ℂ) + Complex.I * t)).re - Real.log (abs t)| ≤ 5 / t ^ 2 := by sorry

