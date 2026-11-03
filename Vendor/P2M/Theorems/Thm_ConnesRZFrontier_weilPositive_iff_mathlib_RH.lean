import Vendor.P2M.Definitions.Def_ConnesRZ_weil_defs
import Mathlib.NumberTheory.LSeries.Nonvanishing
import P2M.Util
import Vendor.P2M.Sol.S_ConnesRZFrontier_weilPositive_iff_mathlib_RH
set_option autoImplicit false
open Complex

theorem ConnesRZFrontier.weilPositive_iff_mathlib_RH :
    (∀ g : ℝ → ℂ, ConnesRZ.IsTest g →
      0 ≤ (ConnesRZ.weilDistribution (ConnesRZ.conv g (ConnesRZ.starInv g))).re) ↔
    RiemannHypothesis := by p2m_exact_reverting @_root_.P2MW.S_ConnesRZFrontier_weilPositive_iff_mathlib_RH.solution

