-- GENERATED statement from Prove2me fb1c40c9-2159-495d-9814-562fc21dfa56 (accepted submission 115ab315-5bfd-40ea-afe9-a25e32a5b7c3, waitingintime; statement by waitingintime) :: ConnesRZ.spectral_weil_pair_hasSum
-- (platform statement verbatim from intake/raw/prove2me_fetch@0fcc3b59/ConnesRZ/Theorems/Thm_ConnesRZ_spectral_weil_pair_hasSum.lean; its proof is the vendored theorem ConnesRZ.spectral_weil_pair_hasSum of Vendor/P2M, mathlib_rev 0df444a).
-- Generator: scripts/pipeline/nodes_p2m.py (unit 31). The platform name is taken by the vendored theorem, so the node is RH.P2M.ConnesRZ.spectral_weil_pair_hasSum.
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_P2M_ConnesRZ_spectral_weil_pair_hasSum
import Vendor.P2M.Definitions.Def_ConnesRZ_weil_defs

open Complex MeasureTheory Set

open ConnesRZ

namespace RH.P2M

@[blueprint "thm:rh-p2m-connesrz-spectral-weil-pair-hassum"]
theorem ConnesRZ.spectral_weil_pair_hasSum (f g : ℝ → ℂ) (hf : ContDiff ℝ 2 f)
    (hg : Continuous g) (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) :
    HasSum (fun ρ : {s : ℂ // IsCriticalZero s} =>
      (zeroMult ρ.1 : ℂ) * (mellinHat f ρ.1 *
        (starRingEnd ℂ) (mellinHat g (1 - (starRingEnd ℂ) ρ.1))))
      (weilDistribution (conv f (starInv g))) := by p2m_exact_reverting @P2MW.S_RH_P2M_ConnesRZ_spectral_weil_pair_hasSum.solution

end RH.P2M
