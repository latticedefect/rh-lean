-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/GluedGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: GluedGenus) :: RH.GluedGenus.siegelMass_sixteen
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/GluedGenus.lean; laid out at the pin as module Plans.Dec12.GluedGenus = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_siegelMass_sixteen
import Definitions.Def_U64_GluedGenus

namespace RH.GluedGenus

section

/-- Siegel's mass in rank 16 is `691 / 277667181515243520000`. -/
@[blueprint "thm:rh-gluedgenus-siegelmass-sixteen"]
theorem siegelMass_sixteen : siegelMass 16 = 691 / 277667181515243520000 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_siegelMass_sixteen.solution

end

end RH.GluedGenus
