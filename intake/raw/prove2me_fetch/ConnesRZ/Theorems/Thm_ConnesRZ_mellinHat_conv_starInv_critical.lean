import Mathlib
import Definitions.Def_ConnesRZ_weil_defs

open Complex

namespace ConnesRZ

theorem mellinHat_conv_starInv_critical (g : ℝ → ℂ) (hg : IsTest g) (r : ℝ) :
    mellinHat (conv g (starInv g)) (1 / 2 + I * r) =
      ((‖mellinHat g (1 / 2 + I * r)‖ ^ 2 : ℝ) : ℂ) := by sorry

end ConnesRZ
