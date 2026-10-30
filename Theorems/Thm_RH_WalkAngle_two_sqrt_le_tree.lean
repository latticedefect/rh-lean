-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_walk_angle.md
-- (Tom: "lean please", on the walk-angle reading of the Ramanujan gap); statement only, by sorry.
-- Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import P2M.Util
import Solutions.S_RH_WalkAngle_two_sqrt_le_tree
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Real

namespace RH.WalkAngle

/-- **The tree eigenvalue is at least `2√q`.** On the `(q+1)`-regular tree an eigenfunction with real spectral parameter
`σ` has eigenvalue `q^σ + q^(1−σ)`; it is never below the Ramanujan bound `2√q` (AM–GM). -/
@[blueprint "thm:walkangle-two-sqrt-le-tree"]
theorem two_sqrt_le_tree (q : ℝ) (hq : 0 < q) (σ : ℝ) : 2 * √q ≤ q ^ σ + q ^ (1 - σ) := by p2m_exact_reverting @P2MW.S_RH_WalkAngle_two_sqrt_le_tree.solution

end RH.WalkAngle
