-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/GluedGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: GluedGenus) :: RH.GluedGenus.mass_rank8
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/GluedGenus.lean; laid out at the pin as module Plans.Dec12.GluedGenus = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_mass_rank8
import Definitions.Def_U64_GluedGenus

namespace RH.GluedGenus

section

/-- The mass formula in rank 8: `1 / |Aut E8|` is Siegel's product. -/
@[blueprint "thm:rh-gluedgenus-mass-rank8"]
theorem mass_rank8 : mass rank8 = siegelMass 8 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_mass_rank8.solution

end

end RH.GluedGenus
