-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_walk_angle.md
-- (Tom: "lean please", on the walk-angle reading of the Ramanujan gap); statement only, by sorry.
-- Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import P2M.Util
import Solutions.S_RH_WalkAngle_tree_on_line
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Real

namespace RH.WalkAngle

/-- **On the line the eigenvalue is real and inside the bound.** For `s = 1/2 + i t`,
`q^s + q^(1−s) = 2√q · cos(t log q)`. -/
@[blueprint "thm:walkangle-tree-on-line"]
theorem tree_on_line (q : ℝ) (hq : 0 < q) (t : ℝ) :
    (q : ℂ) ^ ((1 / 2 : ℂ) + t * Complex.I) + (q : ℂ) ^ (1 - ((1 / 2 : ℂ) + t * Complex.I))
      = ((2 * √q * Real.cos (t * Real.log q) : ℝ) : ℂ) := by p2m_exact_reverting @P2MW.S_RH_WalkAngle_tree_on_line.solution

end RH.WalkAngle
