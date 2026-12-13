-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/MyersPerry.lean@0d502360d (whole file; commit 0d502360d, plans 2026-12-12/glued genus: MyersPerry) :: RH.GluedGenus.ladder_top
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/MyersPerry.lean; laid out at the pin as module Plans.Dec12.MyersPerry = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_ladder_top
import Definitions.Def_U64_Ladder
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.Real.Basic

namespace RH.GluedGenus

section
open Finset

/-- **The top of a ladder.** `[d + 1]`'s trace is its lower `d` steps plus the top step `s^d` (`p^{d/2}`). On the proof
path it names the top exponent of a ladder. -/
@[blueprint "thm:rh-gluedgenus-ladder-top"]
theorem ladder_top (d : ℕ) (s : ℝ) :
    ladder (d + 1) s = ∑ j ∈ range d, s ^ ((2 * j : ℤ) - d) + s ^ (d : ℤ) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_ladder_top.solution

end

end RH.GluedGenus
