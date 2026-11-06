-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/CoxeterFrobenius.lean@3fa75e06 (whole file; commit 3fa75e06, recomputed E197 traces) :: RH.Connect.CoxeterFrobenius.e2_is_minus_points_167
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/CoxeterFrobenius.lean; laid out at the pin as module Plans.Nov01.CoxeterFrobenius = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_CoxeterFrobenius_e2_is_minus_points_167
import Definitions.Def_RH_Lattice_CoxeterFrobenius

namespace RH.Connect.CoxeterFrobenius

section

/-- The second symmetric function of 9, -12, 16 equals minus the point count of the curve at 167. -/
@[blueprint "thm:rh-connect-coxeterfrobenius-e2-is-minus-points-167"]
theorem e2_is_minus_points_167 : ((9 : ℤ) * (-12) + 9 * 16 + (-12) * 16) = - (numPoints 167 : ℤ) := by p2m_exact_reverting @P2MW.S_RH_Connect_CoxeterFrobenius_e2_is_minus_points_167.solution

end

end RH.Connect.CoxeterFrobenius
