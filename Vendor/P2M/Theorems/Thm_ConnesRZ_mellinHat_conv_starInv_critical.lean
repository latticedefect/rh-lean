import Mathlib
import Vendor.P2M.Definitions.Def_ConnesRZ_weil_defs
import P2M.Util
import Vendor.P2M.Sol.S_ConnesRZ_mellinHat_conv_starInv_critical

open Complex

namespace ConnesRZ

theorem mellinHat_conv_starInv_critical (g : ℝ → ℂ) (hg : IsTest g) (r : ℝ) :
    mellinHat (conv g (starInv g)) (1 / 2 + I * r) =
      ((‖mellinHat g (1 / 2 + I * r)‖ ^ 2 : ℝ) : ℂ) := by p2m_exact_reverting @_root_.P2MW.S_ConnesRZ_mellinHat_conv_starInv_critical.solution

end ConnesRZ
