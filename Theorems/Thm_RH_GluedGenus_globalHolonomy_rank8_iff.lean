-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/GluedGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: GluedGenus) :: RH.GluedGenus.globalHolonomy_rank8_iff
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/GluedGenus.lean; laid out at the pin as module Plans.Dec12.GluedGenus = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_globalHolonomy_rank8_iff
import Definitions.Def_U64_GluedGenus

namespace RH.GluedGenus

section

/-- In rank 8 the open field is one statement: an 8-dimensional continuous `ℓ`-adic representation
of the absolute Galois group of `ℚ` with Frobenius trace `1 + p + ⋯ + p⁶ + p³` at almost every
prime. -/
@[blueprint "thm:rh-gluedgenus-globalholonomy-rank8-iff"]
theorem globalHolonomy_rank8_iff :
    GlobalHolonomy rank8 ↔ HasGaloisRep 8 (fun p => (e8Neighbours p : ℚ)) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_globalHolonomy_rank8_iff.solution

end

end RH.GluedGenus
