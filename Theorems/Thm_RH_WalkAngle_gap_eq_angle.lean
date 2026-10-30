-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_walk_angle.md
-- (Tom: "lean please", on the walk-angle reading of the Ramanujan gap); statement only, by sorry.
-- Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import P2M.Util
import Solutions.S_RH_WalkAngle_gap_eq_angle
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Real

namespace RH.WalkAngle

/-- **The gap is an angle.** If the walk angle `θ ∈ [0, π/2]` has `cos² θ = 1/(q+1)` (the backward-step probability),
then the Ramanujan gap is `(√q − 1)² = 2(q+1) · sin²(θ − π/4)`: how far `θ` sits from the balance angle `π/4`. -/
@[blueprint "thm:walkangle-gap-eq-angle"]
theorem gap_eq_angle (q : ℝ) (hq : 0 < q) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2)
    (hθ : Real.cos θ ^ 2 = 1 / (q + 1)) :
    (√q - 1) ^ 2 = 2 * (q + 1) * Real.sin (θ - π / 4) ^ 2 := by p2m_exact_reverting @P2MW.S_RH_WalkAngle_gap_eq_angle.solution

end RH.WalkAngle
