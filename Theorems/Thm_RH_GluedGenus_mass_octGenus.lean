-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/OctGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: OctGenus) :: RH.GluedGenus.mass_octGenus
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/OctGenus.lean; laid out at the pin as module Plans.Dec12.OctGenus = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_mass_octGenus
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_OctGenus

namespace RH.GluedGenus

section

/-- **Gross's mass formula for `G₂`**: the mass `1/12096` of the octonion genus is `|ζ(−1) ζ(−5)| / 4`. On the proof path
it is the mass identity of the octonion genus, as `mass_rank8` is `E8`'s. -/
@[blueprint "thm:rh-gluedgenus-mass-octgenus"]
theorem mass_octGenus : mass octGenus = g2Mass := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_mass_octGenus.solution

end

end RH.GluedGenus
