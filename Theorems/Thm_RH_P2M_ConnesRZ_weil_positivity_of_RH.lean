-- GENERATED statement from Prove2me cc989399-02ab-4a37-a06c-bed0555b8a9a (accepted submission adc12c06-e8fa-41b9-af18-d8e71e465c07, Lucas; statement by Lucas) :: ConnesRZ.weil_positivity_of_RH
-- (platform statement verbatim from intake/raw/prove2me_fetch@0fcc3b59/ConnesRZ/Theorems/Thm_ConnesRZ_weil_positivity_of_RH.lean; its proof is the vendored theorem ConnesRZ.weil_positivity_of_RH of Vendor/P2M, mathlib_rev 0df444a).
-- Generator: scripts/pipeline/nodes_p2m.py (unit 31). The platform name is taken by the vendored theorem, so the node is RH.P2M.ConnesRZ.weil_positivity_of_RH.
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_P2M_ConnesRZ_weil_positivity_of_RH
import Mathlib
import Vendor.P2M.Definitions.Def_ConnesRZ_weil_defs

open Complex

open ConnesRZ

namespace RH.P2M

@[blueprint "thm:rh-p2m-connesrz-weil-positivity-of-rh"]
theorem ConnesRZ.weil_positivity_of_RH (hRH : ∀ s : ℂ, IsCriticalZero s → s.re = 1 / 2)
    (g : ℝ → ℂ) (hg : IsTest g) :
    0 ≤ (weilDistribution (conv g (starInv g))).re := by p2m_exact_reverting @P2MW.S_RH_P2M_ConnesRZ_weil_positivity_of_RH.solution

end RH.P2M
