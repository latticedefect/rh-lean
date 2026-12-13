-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/OctGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: OctGenus) :: RH.GluedGenus.balanced_octGenus
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/OctGenus.lean; laid out at the pin as module Plans.Dec12.OctGenus = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_balanced_octGenus
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_OctGenus

namespace RH.GluedGenus

section

/-- One class: the octonion genus is balanced at every prime. -/
@[blueprint "thm:rh-gluedgenus-balanced-octgenus"]
theorem balanced_octGenus : Balanced octGenus := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_balanced_octGenus.solution

end

end RH.GluedGenus
