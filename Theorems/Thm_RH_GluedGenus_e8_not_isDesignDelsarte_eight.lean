-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Designs.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Designs) :: RH.GluedGenus.e8_not_isDesignDelsarte_eight
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Designs.lean; laid out at the pin as module Plans.Dec12.Designs = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_e8_not_isDesignDelsarte_eight
import Definitions.Def_U64_Designs
import Mathlib.Data.Finset.Defs

namespace RH.GluedGenus

section
open Finset

/-- **The E8 roots fail Delsarte's test in degree 8**: the Gegenbauer sum is `1555200`. -/
@[blueprint "thm:rh-gluedgenus-e8-not-isdesigndelsarte-eight"]
theorem e8_not_isDesignDelsarte_eight : ¬ IsDesignDelsarte 8 2 e8Roots := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_e8_not_isDesignDelsarte_eight.solution

end

end RH.GluedGenus
