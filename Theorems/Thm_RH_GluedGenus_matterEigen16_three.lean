-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Ladder.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Ladder) :: RH.GluedGenus.matterEigen16_three
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Ladder.lean; laid out at the pin as module Plans.Dec12.Ladder = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_matterEigen16_three
import Definitions.Def_U64_Ladder
import Definitions.Def_RH_Triangle_LadderRing
import Mathlib.Data.Finset.Defs

namespace RH.GluedGenus

section
open Finset

/-- **The prediction at 3.** With `τ(3) = 252` the matter eigenvalue of rank 16 at `p = 3` is
`252 · 40 + 81 · 1093 + 2187 = 100800`. On the proof path it is the value a 3-neighbour count would test. -/
@[blueprint "thm:rh-gluedgenus-mattereigen16-three"]
theorem matterEigen16_three : matterEigen16 (RH.LadderRing.tauc 3) 3 = 100800 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_matterEigen16_three.solution

end

end RH.GluedGenus
