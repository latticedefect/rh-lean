-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/OctGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: OctGenus) :: RH.GluedGenus.hasGaloisRep_octGenus
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/OctGenus.lean; laid out at the pin as module Plans.Dec12.OctGenus = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_hasGaloisRep_octGenus
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_OctGenus

namespace RH.GluedGenus

section

/-- **The octonion holonomy.** `ε⁰ ⊕ ε¹ ⊕ ⋯ ⊕ ε⁶` (at `ℓ = 2`, away from `{2}`) is a continuous 7-dimensional `ℓ`-adic
representation of `Gal(ℚ̄/ℚ)` whose Frobenius trace at `p` is `g2Degree p + 1`. On the proof path it is the Galois side
of the octonion genus, the analogue of `hasGaloisRep_e8`. -/
@[blueprint "thm:rh-gluedgenus-hasgaloisrep-octgenus"]
theorem hasGaloisRep_octGenus : HasGaloisRep 7 (fun p => (g2Degree p : ℚ) + 1) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_hasGaloisRep_octGenus.solution

end

end RH.GluedGenus
