import Mathlib
import Vendor.P2M.Theorems.Thm_Zeta23_MuFields_re_digamma_mono
import P2M.Util
import Vendor.P2M.Sol.S_ConnesGreen_gammaBracket_le_of_abs_le
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Complex

theorem ConnesGreen.gammaBracket_le_of_abs_le (B r : ℝ) (hB : 0 ≤ B) (hBr : B ≤ |r|) :
    (Complex.digamma (1 / 4 + I * B / 2)).re - Real.log Real.pi ≤
      (Complex.digamma (1 / 4 + I * r / 2)).re - Real.log Real.pi := by p2m_exact_reverting @_root_.P2MW.S_ConnesGreen_gammaBracket_le_of_abs_le.solution

