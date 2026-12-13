-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/OctGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: OctGenus) :: RH.GluedGenus.g2F2Order_eq
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/OctGenus.lean; laid out at the pin as module Plans.Dec12.OctGenus = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_g2F2Order_eq
import Definitions.Def_U64_OctGenus

namespace RH.GluedGenus

section

/-- `|G₂(𝔽₂)| = 12096`. On the proof path it is the weight of the one class of the octonion genus. -/
@[blueprint "thm:rh-gluedgenus-g2f2order-eq"]
theorem g2F2Order_eq : g2F2Order = 12096 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_g2F2Order_eq.solution

end

end RH.GluedGenus
