-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/Rank16Count.lean@0d502360d (whole file; commit 0d502360d, plans 2026-12-12/glued genus: Rank16Count) :: RH.GluedGenus.count_three
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/Rank16Count.lean; laid out at the pin as module Plans.Dec12.Rank16Count = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_count_three
import Definitions.Def_U64_Congruence691
import Definitions.Def_U64_Rank16Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Rat.Defs

namespace RH.GluedGenus

section
open RH.Rank16Holonomy

/-- **The prediction at 3.** `405 · (1 + 3 + 9 + 27)(1 + 3¹¹ − τ(3)) / 691 = 4147200` `D16⁺`-neighbours of `E8 ⊕ E8` at
3, out of `d16Neighbours 3 = 7176640`. On the proof path it is the value a 3-neighbour count would test. -/
@[blueprint "thm:rh-gluedgenus-count-three"]
theorem count_three :
    405 * ((1 + 3 + 3 ^ 2 + 3 ^ 3) * (1 + (3 : ℚ) ^ 11 - tau 3)) / 691 = 4147200 ∧ d16Neighbours 3 = 7176640 := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_count_three.solution

end

end RH.GluedGenus
