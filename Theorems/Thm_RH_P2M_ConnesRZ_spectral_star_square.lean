-- GENERATED statement from Prove2me 3aa934b0-85e5-4824-8d28-0e6645290d31 (accepted submission 035ad7cb-3759-4c6d-af96-259d0ea71a9b, waitingintime; statement by waitingintime) :: ConnesRZ.spectral_star_square
-- (platform statement verbatim from intake/raw/prove2me_fetch@0fcc3b59/ConnesRZ/Theorems/Thm_ConnesRZ_spectral_star_square.lean; its proof is the vendored theorem ConnesRZ.spectral_star_square of Vendor/P2M, mathlib_rev 0df444a).
-- Generator: scripts/pipeline/nodes_p2m.py (unit 31). The platform name is taken by the vendored theorem, so the node is RH.P2M.ConnesRZ.spectral_star_square.
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_P2M_ConnesRZ_spectral_star_square
import Vendor.P2M.Definitions.Def_ConnesRZ_weil_defs

open Complex MeasureTheory

open ConnesRZ

namespace RH.P2M

@[blueprint "thm:rh-p2m-connesrz-spectral-star-square"]
theorem ConnesRZ.spectral_star_square (g : ℝ → ℂ) (hg : IsTest g) :
    HasSum (fun ρ : {s : ℂ // IsCriticalZero s} =>
      (zeroMult ρ.1 : ℂ) * (mellinHat g ρ.1 *
        (starRingEnd ℂ) (mellinHat g (1 - (starRingEnd ℂ) ρ.1))))
      (weilDistribution (conv g (starInv g))) := by p2m_exact_reverting @P2MW.S_RH_P2M_ConnesRZ_spectral_star_square.solution

end RH.P2M
