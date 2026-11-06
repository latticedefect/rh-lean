-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/CoxeterFrobenius.lean@3fa75e06 (whole file; commit 3fa75e06, recomputed E197 traces) :: RH.Connect.CoxeterFrobenius.trace_59
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/CoxeterFrobenius.lean; laid out at the pin as module Plans.Nov01.CoxeterFrobenius = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_CoxeterFrobenius_trace_59
import Definitions.Def_RH_Lattice_CoxeterFrobenius

namespace RH.Connect.CoxeterFrobenius

section

/-- `aP 59 = 0` and `numPoints 59 = 60`. -/
@[blueprint "thm:rh-connect-coxeterfrobenius-trace-59"]
theorem trace_59 : aP 59 = 0 ∧ numPoints 59 = 60 := by p2m_exact_reverting @P2MW.S_RH_Connect_CoxeterFrobenius_trace_59.solution

end

end RH.Connect.CoxeterFrobenius
