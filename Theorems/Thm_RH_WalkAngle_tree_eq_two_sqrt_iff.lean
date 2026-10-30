-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_walk_angle.md
-- (Tom: "lean please", on the walk-angle reading of the Ramanujan gap); statement only, by sorry.
-- Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import P2M.Util
import Solutions.S_RH_WalkAngle_tree_eq_two_sqrt_iff
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Real

namespace RH.WalkAngle

/-- **Equality exactly at the balance point.** For `q > 1`, `q^σ + q^(1−σ) = 2√q` if and only if `σ = 1/2`: the
symmetric point of `σ ↔ 1 − σ`, where the forward weight `q` and the backward weight `1` balance. -/
@[blueprint "thm:walkangle-tree-eq-two-sqrt-iff"]
theorem tree_eq_two_sqrt_iff (q : ℝ) (hq : 1 < q) (σ : ℝ) :
    q ^ σ + q ^ (1 - σ) = 2 * √q ↔ σ = 1 / 2 := by p2m_exact_reverting @P2MW.S_RH_WalkAngle_tree_eq_two_sqrt_iff.solution

end RH.WalkAngle
