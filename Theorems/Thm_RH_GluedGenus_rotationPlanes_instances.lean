-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/MyersPerry.lean@0d502360d (whole file; commit 0d502360d, plans 2026-12-12/glued genus: MyersPerry) :: RH.GluedGenus.rotationPlanes_instances
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/MyersPerry.lean; laid out at the pin as module Plans.Dec12.MyersPerry = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_rotationPlanes_instances
import Definitions.Def_U64_MyersPerry
import Mathlib.Data.Finset.Defs

namespace RH.GluedGenus

section
open Finset

/-- **Instances.** `D = 8, 16, 24` have `3, 7, 11` rotation planes. -/
@[blueprint "thm:rh-gluedgenus-rotationplanes-instances"]
theorem rotationPlanes_instances :
    rotationPlanes 8 = 3 ∧ rotationPlanes 16 = 7 ∧ rotationPlanes 24 = 11 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_rotationPlanes_instances.solution

end

end RH.GluedGenus
