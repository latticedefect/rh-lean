-- GENERATED statement from Prove2me 9af28805-41b4-4416-9b42-bdf30c63dca3 (accepted submission c868df42-aaba-43d7-a385-cca362419f54, waitingintime; statement by Lucas) :: ConnesRZ.weil_positivity_implies_RH
-- (platform statement verbatim from intake/raw/prove2me_fetch@0fcc3b59/ConnesRZ/Theorems/Thm_ConnesRZ_weil_positivity_implies_RH.lean; its proof is the vendored theorem ConnesRZ.weil_positivity_implies_RH of Vendor/P2M, mathlib_rev 0df444a).
-- Generator: scripts/pipeline/nodes_p2m.py (unit 31). The platform name is taken by the vendored theorem, so the node is RH.P2M.ConnesRZ.weil_positivity_implies_RH.
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_P2M_ConnesRZ_weil_positivity_implies_RH
import Mathlib
import Vendor.P2M.Definitions.Def_ConnesRZ_weil_defs

open Complex

open ConnesRZ

namespace RH.P2M

@[blueprint "thm:rh-p2m-connesrz-weil-positivity-implies-rh"]
theorem ConnesRZ.weil_positivity_implies_RH
    (hpos : ∀ g : ℝ → ℂ, IsTest g → 0 ≤ (weilDistribution (conv g (starInv g))).re) :
    ∀ s : ℂ, IsCriticalZero s → s.re = 1 / 2 := by p2m_exact_reverting @P2MW.S_RH_P2M_ConnesRZ_weil_positivity_implies_RH.solution

end RH.P2M
