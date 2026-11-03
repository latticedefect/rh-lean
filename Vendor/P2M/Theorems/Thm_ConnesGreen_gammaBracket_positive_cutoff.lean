import Mathlib
import Vendor.P2M.Theorems.Thm_ConnesGreen_digamma_stirling_log_abs
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_gammaBracket_positive_cutoff
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex

theorem ConnesGreen.gammaBracket_positive_cutoff :
    1 ≤ (Complex.digamma (1 / 4 + I * ((2 * Real.exp (6 + |Real.log Real.pi|) : ℝ) : ℂ) / 2)).re - Real.log Real.pi := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_gammaBracket_positive_cutoff.solution

