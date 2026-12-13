-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/OctGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: OctGenus) :: RH.GluedGenus.isHeckeEigen_octGenus
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/OctGenus.lean; laid out at the pin as module Plans.Dec12.OctGenus = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_isHeckeEigen_octGenus
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_OctGenus

namespace RH.GluedGenus

section

/-- The constant function is a common eigenvector, with eigenvalue `g2Degree p` at `p`. -/
@[blueprint "thm:rh-gluedgenus-isheckeeigen-octgenus"]
theorem isHeckeEigen_octGenus : IsHeckeEigen octGenus (fun _ => 1) (fun p => (g2Degree p : ℚ)) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_isHeckeEigen_octGenus.solution

end

end RH.GluedGenus
