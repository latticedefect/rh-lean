-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_walk_angle.md
-- (Tom: "lean please", on the walk-angle reading of the Ramanujan gap); statement only, by sorry.
-- Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import P2M.Util
import Solutions.S_RH_WalkAngle_gap_three
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Real

namespace RH.WalkAngle

/-- **q = 3.** The walk angle is `π/3`, and the gap is `(√3 − 1)² = 2 tan(π/3 − π/4)`. -/
@[blueprint "thm:walkangle-gap-three"]
theorem gap_three : (√3 - 1) ^ 2 = 2 * Real.tan (π / 3 - π / 4) := by p2m_exact_reverting @P2MW.S_RH_WalkAngle_gap_three.solution

end RH.WalkAngle
