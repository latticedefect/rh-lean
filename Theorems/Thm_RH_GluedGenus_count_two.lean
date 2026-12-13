-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Rank16Count.lean@0d502360d (whole file; commit 0d502360d, plans 2026-12-12/glued genus: Rank16Count) :: RH.GluedGenus.count_two
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Rank16Count.lean; laid out at the pin as module Plans.Dec12.Rank16Count = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_count_two
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_Rank16Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Rat.Defs

namespace RH.GluedGenus

section
open RH.Rank16Holonomy

/-- **The count at 2 is the measured one.** `405 · (1 + 2 + 4 + 8)(1 + 2¹¹ − τ(2)) / 691 = 18225`, the record's
`D16⁺`-neighbour count of `E8 ⊕ E8` at 2 (`nbr16Two 0 1`). On the proof path it checks the count formula against the
receipt at the one prime where the genus's counts are measured. -/
@[blueprint "thm:rh-gluedgenus-count-two"]
theorem count_two :
    (nbr16Two 0 1 : ℚ) = 405 * ((1 + 2 + 2 ^ 2 + 2 ^ 3) * (1 + (2 : ℚ) ^ 11 - tau 2)) / 691 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_count_two.solution

end

end RH.GluedGenus
