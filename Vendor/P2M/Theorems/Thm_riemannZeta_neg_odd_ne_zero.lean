import Mathlib
import P2M.Util
import Vendor.P2M.Sol.S_riemannZeta_neg_odd_ne_zero

open Complex

theorem riemannZeta_neg_odd_ne_zero (n : ℕ) (hn : Odd n) :
    riemannZeta (-(n : ℂ)) ≠ 0 := by p2m_exact_reverting @_root_.P2MW.S_riemannZeta_neg_odd_ne_zero.solution
