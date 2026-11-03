import Mathlib
import Vendor.P2M.Definitions.Def_ConnesRZ_weil_defs
import P2M.Util
import Vendor.P2M.Sol.S_ConnesRZ_weil_positivity_of_RH

open Complex

namespace ConnesRZ

theorem weil_positivity_of_RH (hRH : ∀ s : ℂ, IsCriticalZero s → s.re = 1 / 2)
    (g : ℝ → ℂ) (hg : IsTest g) :
    0 ≤ (weilDistribution (conv g (starInv g))).re := by p2m_exact_reverting @_root_.P2MW.S_ConnesRZ_weil_positivity_of_RH.solution

end ConnesRZ
