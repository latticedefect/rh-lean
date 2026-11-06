-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/CoxeterFrobenius.lean@3fa75e06 (whole file; commit 3fa75e06, recomputed E197 traces) :: RH.Connect.CoxeterFrobenius.traces_first_ten
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/CoxeterFrobenius.lean; laid out at the pin as module Plans.Nov01.CoxeterFrobenius = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_CoxeterFrobenius_traces_first_ten
import Definitions.Def_RH_Lattice_CoxeterFrobenius

namespace RH.Connect.CoxeterFrobenius

section

/-- `[aP 2, aP 3, aP 5, aP 7, aP 11, aP 13, aP 17, aP 19, aP 23, aP 29] = [-2, 0, 0, -3, 4, -2, -8, -3, -3, 7]`. -/
@[blueprint "thm:rh-connect-coxeterfrobenius-traces-first-ten"]
theorem traces_first_ten :
    [aP 2, aP 3, aP 5, aP 7, aP 11, aP 13, aP 17, aP 19, aP 23, aP 29] = [-2, 0, 0, -3, 4, -2, -8, -3, -3, 7] := by p2m_exact_reverting @P2MW.S_RH_Connect_CoxeterFrobenius_traces_first_ten.solution

end

end RH.Connect.CoxeterFrobenius
