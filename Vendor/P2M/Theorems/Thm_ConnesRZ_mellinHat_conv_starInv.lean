import Vendor.P2M.Definitions.Def_ConnesRZ_weil_defs
import P2M.Util
import Vendor.P2M.Sol.S_ConnesRZ_mellinHat_conv_starInv

open Complex MeasureTheory

namespace ConnesRZ

theorem mellinHat_conv_starInv (g : ℝ → ℂ) (hg : IsTest g) (z : ℂ) :
    mellinHat (conv g (starInv g)) z =
      mellinHat g z * (starRingEnd ℂ) (mellinHat g (1 - (starRingEnd ℂ) z)) := by p2m_exact_reverting @_root_.P2MW.S_ConnesRZ_mellinHat_conv_starInv.solution

end ConnesRZ
