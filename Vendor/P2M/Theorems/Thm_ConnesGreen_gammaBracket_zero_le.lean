import Mathlib
import Vendor.P2M.Theorems.Thm_ConnesGreen_digamma_re_vertical_minimum
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_gammaBracket_zero_le
set_option autoImplicit false
open Complex

theorem ConnesGreen.gammaBracket_zero_le (r : ℝ) : (Complex.digamma (1 / 4 : ℂ)).re - Real.log Real.pi ≤
      (Complex.digamma (1 / 4 + I * r / 2)).re - Real.log Real.pi := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_gammaBracket_zero_le.solution

