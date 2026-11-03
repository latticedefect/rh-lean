-- GENERATED statement from Prove2me 56799495-69f0-46c6-8973-d2c714cfbe4a (accepted submission e67e98c3-4ec4-4fdb-81a5-9eb95b3ce4e4, waitingintime; statement by waitingintime) :: ConnesGreen.positiveSupportRadius_positive
-- (platform statement verbatim from intake/raw/prove2me_fetch@0fcc3b59/ConnesGreen/Theorems/Thm_ConnesGreen_positiveSupportRadius_positive.lean; its proof is the vendored theorem ConnesGreen.positiveSupportRadius_positive of Vendor/P2M, mathlib_rev 0df444a).
-- Generator: scripts/pipeline/nodes_p2m.py (unit 31). The platform name is taken by the vendored theorem, so the node is RH.P2M.ConnesGreen.positiveSupportRadius_positive.
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_P2M_ConnesGreen_positiveSupportRadius_positive
import Vendor.P2M.Definitions.Def_ConnesGreen_small_support_constants
import Vendor.P2M.Definitions.Def_ConnesGreen_canonical_model

open Complex MeasureTheory ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect.ConnesNative Set
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

open ConnesGreen

namespace RH.P2M

@[blueprint "thm:rh-p2m-connesgreen-positivesupportradius-positive"]
theorem ConnesGreen.positiveSupportRadius_positive : 0 < positiveSupportRadius := by p2m_exact_reverting @P2MW.S_RH_P2M_ConnesGreen_positiveSupportRadius_positive.solution

end RH.P2M
