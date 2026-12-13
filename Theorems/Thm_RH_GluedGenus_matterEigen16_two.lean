-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Ladder.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Ladder) :: RH.GluedGenus.matterEigen16_two
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Ladder.lean; laid out at the pin as module Plans.Dec12.Ladder = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_matterEigen16_two
import Definitions.Def_U64_Ladder
import Definitions.Def_RH_Triangle_LadderRing
import Mathlib.Data.Finset.Defs

namespace RH.GluedGenus

section
open Finset

/-- At `p = 2` with `τ(2) = −24` the matter eigenvalue is `1800`. -/
@[blueprint "thm:rh-gluedgenus-mattereigen16-two"]
theorem matterEigen16_two : matterEigen16 (RH.LadderRing.tauc 2) 2 = 1800 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_matterEigen16_two.solution

end

end RH.GluedGenus
