import Mathlib
import Definitions.Def_ConnesRZ_weil_defs

open Complex

namespace ConnesRZ

theorem weil_positivity_of_RH (hRH : ∀ s : ℂ, IsCriticalZero s → s.re = 1 / 2)
    (g : ℝ → ℂ) (hg : IsTest g) :
    0 ≤ (weilDistribution (conv g (starInv g))).re := by sorry

end ConnesRZ
