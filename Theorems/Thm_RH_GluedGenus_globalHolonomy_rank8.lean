-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/E8Holonomy.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: E8Holonomy) :: RH.GluedGenus.globalHolonomy_rank8
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/E8Holonomy.lean; laid out at the pin as module Plans.Dec12.E8Holonomy = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_globalHolonomy_rank8
import Definitions.Def_U64_GluedGenus

namespace RH.GluedGenus

section

/-- **The global holonomy of the rank-8 genus holds**: every eigen-system of its gluing operators is the system of
Frobenius traces of a continuous 8-dimensional `ℓ`-adic representation of `Gal(ℚ̄/ℚ)`. -/
@[blueprint "thm:rh-gluedgenus-globalholonomy-rank8"]
theorem globalHolonomy_rank8 : GlobalHolonomy rank8 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_globalHolonomy_rank8.solution

end

end RH.GluedGenus
