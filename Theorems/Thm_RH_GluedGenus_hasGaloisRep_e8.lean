-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/E8Holonomy.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: E8Holonomy) :: RH.GluedGenus.hasGaloisRep_e8
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/E8Holonomy.lean; laid out at the pin as module Plans.Dec12.E8Holonomy = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_hasGaloisRep_e8
import Definitions.Def_U64_GluedGenus

namespace RH.GluedGenus

section

/-- The gluing eigen-system of `E8` has a Galois representation (at `ℓ = 2`, away from `{2}`). -/
@[blueprint "thm:rh-gluedgenus-hasgaloisrep-e8"]
theorem hasGaloisRep_e8 : HasGaloisRep 8 (fun p => (e8Neighbours p : ℚ)) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_hasGaloisRep_e8.solution

end

end RH.GluedGenus
