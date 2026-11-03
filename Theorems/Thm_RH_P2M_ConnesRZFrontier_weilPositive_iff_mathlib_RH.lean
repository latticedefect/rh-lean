-- GENERATED statement from Prove2me 22770c57-ee68-4a0c-96e7-e0ef164a79f9 (accepted submission b4cc23b0-c101-45b0-9fdd-6478977a0780, waitingintime; statement by waitingintime) :: ConnesRZFrontier.weilPositive_iff_mathlib_RH
-- (platform statement verbatim from intake/raw/prove2me_fetch@0fcc3b59/ConnesRZFrontier/Theorems/Thm_ConnesRZFrontier_weilPositive_iff_mathlib_RH.lean; its proof is the vendored theorem ConnesRZFrontier.weilPositive_iff_mathlib_RH of Vendor/P2M, mathlib_rev 0df444a).
-- Generator: scripts/pipeline/nodes_p2m.py (unit 31). The platform name is taken by the vendored theorem, so the node is RH.P2M.ConnesRZFrontier.weilPositive_iff_mathlib_RH.
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_P2M_ConnesRZFrontier_weilPositive_iff_mathlib_RH
import Vendor.P2M.Definitions.Def_ConnesRZ_weil_defs
import Mathlib.NumberTheory.LSeries.Nonvanishing

set_option autoImplicit false
open Complex

open ConnesRZFrontier

namespace RH.P2M

@[blueprint "thm:rh-p2m-connesrzfrontier-weilpositive-iff-mathlib-rh"]
theorem ConnesRZFrontier.weilPositive_iff_mathlib_RH :
    (∀ g : ℝ → ℂ, ConnesRZ.IsTest g →
      0 ≤ (ConnesRZ.weilDistribution (ConnesRZ.conv g (ConnesRZ.starInv g))).re) ↔
    RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_P2M_ConnesRZFrontier_weilPositive_iff_mathlib_RH.solution

end RH.P2M
