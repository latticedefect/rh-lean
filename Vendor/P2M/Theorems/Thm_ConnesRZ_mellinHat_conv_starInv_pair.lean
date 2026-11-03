import Vendor.P2M.Definitions.Def_ConnesRZ_weil_defs
import P2M.Util
import Vendor.P2M.Sol.S_ConnesRZ_mellinHat_conv_starInv_pair
open Complex MeasureTheory Set

theorem ConnesRZ.mellinHat_conv_starInv_pair (f g : ℝ → ℂ) (hf : Continuous f)
    (hg : Continuous g) (hfs : HasCompactSupport f) (hgs : HasCompactSupport g)
    (s : ℂ) :
    mellinHat (conv f (starInv g)) s =
      mellinHat f s * (starRingEnd ℂ) (mellinHat g (1 - (starRingEnd ℂ) s)) := by p2m_exact_reverting @_root_.P2MW.S_ConnesRZ_mellinHat_conv_starInv_pair.solution

