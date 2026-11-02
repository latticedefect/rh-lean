import Theorems.Thm_ConnesRZ_weil_positivity_implies_RH
import Theorems.Thm_ConnesRZ_weil_positivity_of_RH
import Theorems.Thm_riemannHypothesis_iff_zeros_in_strip_on_line
import Definitions.Def_ConnesRZ_weil_defs
import Mathlib.NumberTheory.LSeries.Nonvanishing
set_option autoImplicit false
open Complex

theorem solution :
    (∀ g : ℝ → ℂ, ConnesRZ.IsTest g →
      0 ≤ (ConnesRZ.weilDistribution (ConnesRZ.conv g (ConnesRZ.starInv g))).re) ↔
    RiemannHypothesis := by
  rw [riemannHypothesis_iff_zeros_in_strip_on_line]
  constructor
  · intro hpos s hz hlower hupper
    exact ConnesRZ.weil_positivity_implies_RH hpos s ⟨hz, hlower, hupper⟩
  · intro hstrip g hg
    apply ConnesRZ.weil_positivity_of_RH ?_ g hg
    intro s hs
    exact hstrip s hs.1 hs.2.1 hs.2.2
