import Vendor.P2M.Definitions.Def_ConnesRZ_weil_defs
import P2M.Util
import Vendor.P2M.Sol.S_ConnesRZ_spectral_weil_pair_hasSum
open Complex MeasureTheory Set

theorem ConnesRZ.spectral_weil_pair_hasSum (f g : ℝ → ℂ) (hf : ContDiff ℝ 2 f)
    (hg : Continuous g) (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) :
    HasSum (fun ρ : {s : ℂ // IsCriticalZero s} =>
      (zeroMult ρ.1 : ℂ) * (mellinHat f ρ.1 *
        (starRingEnd ℂ) (mellinHat g (1 - (starRingEnd ℂ) ρ.1))))
      (weilDistribution (conv f (starInv g))) := by p2m_exact_reverting @_root_.P2MW.S_ConnesRZ_spectral_weil_pair_hasSum.solution

