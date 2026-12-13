-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Ladder.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Ladder) :: RH.GluedGenus.tauc_two_three
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Ladder.lean; laid out at the pin as module Plans.Dec12.Ladder = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_tauc_two_three
import Definitions.Def_RH_Triangle_LadderRing
import Mathlib.Data.Finset.Defs

namespace RH.GluedGenus

section
open Finset

/-- `RH.LadderRing.tauc 2 = −24` and `tauc 3 = 252`. -/
@[blueprint "thm:rh-gluedgenus-tauc-two-three"]
theorem tauc_two_three : RH.LadderRing.tauc 2 = -24 ∧ RH.LadderRing.tauc 3 = 252 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_tauc_two_three.solution

end

end RH.GluedGenus
