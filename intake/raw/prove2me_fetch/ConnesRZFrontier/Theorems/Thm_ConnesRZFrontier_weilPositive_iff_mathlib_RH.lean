import Definitions.Def_ConnesRZ_weil_defs
import Mathlib.NumberTheory.LSeries.Nonvanishing
set_option autoImplicit false
open Complex

theorem ConnesRZFrontier.weilPositive_iff_mathlib_RH :
    (∀ g : ℝ → ℂ, ConnesRZ.IsTest g →
      0 ≤ (ConnesRZ.weilDistribution (ConnesRZ.conv g (ConnesRZ.starInv g))).re) ↔
    RiemannHypothesis := by sorry

