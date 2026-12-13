-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Ladder.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Ladder) :: RH.GluedGenus.ladder_one
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Ladder.lean; laid out at the pin as module Plans.Dec12.Ladder = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_ladder_one
import Definitions.Def_U64_Ladder
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic

namespace RH.GluedGenus

section
open Finset

/-- `tr[1] = 1`. -/
@[blueprint "thm:rh-gluedgenus-ladder-one"]
theorem ladder_one (s : ℝ) : ladder 1 s = 1 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_ladder_one.solution

end

end RH.GluedGenus
