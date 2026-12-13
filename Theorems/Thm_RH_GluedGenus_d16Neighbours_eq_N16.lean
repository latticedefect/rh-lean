-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Rank16Count.lean@0d502360d (whole file; commit 0d502360d, plans 2026-12-12/glued genus: Rank16Count) :: RH.GluedGenus.d16Neighbours_eq_N16
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Rank16Count.lean; laid out at the pin as module Plans.Dec12.Rank16Count = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_d16Neighbours_eq_N16
import Definitions.Def_U64_Congruence691
import Definitions.Def_U64_Rank16Defs

namespace RH.GluedGenus

section
open RH.Rank16Holonomy

/-- `d16Neighbours p` read in `ℚ` is `N16 p`. -/
@[blueprint "thm:rh-gluedgenus-d16neighbours-eq-n16"]
theorem d16Neighbours_eq_N16 (p : ℕ) : (d16Neighbours p : ℚ) = N16 p := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_d16Neighbours_eq_N16.solution

end

end RH.GluedGenus
