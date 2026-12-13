-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/OctGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: OctGenus) :: RH.GluedGenus.theta_octGenus_one
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/OctGenus.lean; laid out at the pin as module Plans.Dec12.OctGenus = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_theta_octGenus_one
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_OctGenus
import Definitions.Def_RH_Lattice_Octavians

namespace RH.GluedGenus

section

/-- The first theta coefficient of the octonion genus, `240`, is the number of unit octavians (the list `Omega` of
`RH.Connect.Octavians`, `Omega_length`). On the proof path it ties the genus to the octonion algebra of the record. -/
@[blueprint "thm:rh-gluedgenus-theta-octgenus-one"]
theorem theta_octGenus_one : octGenus.theta 0 1 = RH.Connect.Octavians.Omega.length := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_theta_octGenus_one.solution

end

end RH.GluedGenus
