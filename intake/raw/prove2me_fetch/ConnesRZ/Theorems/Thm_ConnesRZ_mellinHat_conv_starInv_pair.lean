import Definitions.Def_ConnesRZ_weil_defs
open Complex MeasureTheory Set

theorem ConnesRZ.mellinHat_conv_starInv_pair (f g : ℝ → ℂ) (hf : Continuous f)
    (hg : Continuous g) (hfs : HasCompactSupport f) (hgs : HasCompactSupport g)
    (s : ℂ) :
    mellinHat (conv f (starInv g)) s =
      mellinHat f s * (starRingEnd ℂ) (mellinHat g (1 - (starRingEnd ℂ) s)) := by sorry

