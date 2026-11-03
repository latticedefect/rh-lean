import Mathlib
import Vendor.P2M.Theorems.Thm_ConnesGreen_digamma_re_vertical_minimum
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_ConnesGreen_gammaBracket_zero_le -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
set_option autoImplicit false
open Complex
theorem solution (r : ℝ) : (Complex.digamma (1 / 4 : ℂ)).re - Real.log Real.pi ≤
      (Complex.digamma (1 / 4 + I * r / 2)).re - Real.log Real.pi := by
  have h := ConnesGreen.digamma_re_vertical_minimum (1 / 4) (by norm_num) (by norm_num) (r / 2)
  have he : ((1 / 4 : ℝ) : ℂ) + I * ((r / 2 : ℝ) : ℂ) = 1 / 4 + I * r / 2 := by push_cast; ring
  rw [he] at h
  norm_num at h
  exact sub_le_sub_right h _

