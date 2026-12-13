-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Designs.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Designs) :: RH.GluedGenus.e8_isDesignDelsarte_seven
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Designs.lean; laid out at the pin as module Plans.Dec12.Designs = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_e8_isDesignDelsarte_seven
import Definitions.Def_U64_Designs
import Mathlib.Data.Finset.Defs

namespace RH.GluedGenus

section
open Finset

/-- **The E8 roots pass Delsarte's test up to degree 7.** -/
@[blueprint "thm:rh-gluedgenus-e8-isdesigndelsarte-seven"]
theorem e8_isDesignDelsarte_seven : IsDesignDelsarte 7 2 e8Roots := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_e8_isDesignDelsarte_seven.solution

end

end RH.GluedGenus
