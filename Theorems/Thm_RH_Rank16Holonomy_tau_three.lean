-- GENERATED statement from intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Defs.lean@e58ddee4f (whole file; commit e58ddee4f, plans 2026-12-13/rank16 holonomy: Rank16Defs) :: RH.Rank16Holonomy.tau_three
-- (intake copy intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Defs.lean; laid out at the pin as module Plans.Dec13.Rank16Defs = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Rank16Holonomy_tau_three
import Definitions.Def_U64_Rank16Defs

namespace RH.Rank16Holonomy

section

@[blueprint "thm:rh-rank16holonomy-tau-three"]
theorem tau_three : tau 3 = 252 := by p2m_exact_reverting @P2MW.S_RH_Rank16Holonomy_tau_three.solution

end

end RH.Rank16Holonomy
