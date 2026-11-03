import Mathlib.NumberTheory.LSeries.Nonvanishing
import P2M.Util
import Vendor.P2M.Sol.S_riemannHypothesis_iff_zeros_in_strip_on_line
set_option autoImplicit false
open Complex

theorem riemannHypothesis_iff_zeros_in_strip_on_line :
    RiemannHypothesis ↔
      ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 := by p2m_exact_reverting @_root_.P2MW.S_riemannHypothesis_iff_zeros_in_strip_on_line.solution

