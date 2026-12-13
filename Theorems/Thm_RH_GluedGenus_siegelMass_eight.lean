-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/GluedGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: GluedGenus) :: RH.GluedGenus.siegelMass_eight
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/GluedGenus.lean; laid out at the pin as module Plans.Dec12.GluedGenus = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_siegelMass_eight
import Definitions.Def_U64_GluedGenus

namespace RH.GluedGenus

section

/-- Siegel's mass in rank 8 is `1 / 696729600`. -/
@[blueprint "thm:rh-gluedgenus-siegelmass-eight"]
theorem siegelMass_eight : siegelMass 8 = 1 / 696729600 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_siegelMass_eight.solution

end

end RH.GluedGenus
