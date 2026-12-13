-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Ladder.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Ladder) :: RH.GluedGenus.photonEigen_four
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Ladder.lean; laid out at the pin as module Plans.Dec12.Ladder = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_photonEigen_four
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_Ladder
import Mathlib.Data.Finset.Defs

namespace RH.GluedGenus

section
open Finset

/-- At rank 8 the photon eigenvalue is `e8Neighbours`: `1 + p + ⋯ + p⁶ + p³`. -/
@[blueprint "thm:rh-gluedgenus-photoneigen-four"]
theorem photonEigen_four (p : ℕ) : photonEigen 4 p = e8Neighbours p := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_photonEigen_four.solution

end

end RH.GluedGenus
