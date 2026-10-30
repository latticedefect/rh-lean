-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_walk_angle.md §3
-- (Tom: "add it", the self-adjoint + no-Siegel-zero mechanism); statement only, by sorry.
-- Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import P2M.Util
import Solutions.S_RH_WalkAngle_tree_im
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Real

namespace RH.WalkAngle

/-- **The imaginary part of the tree eigenvalue.** For `q > 0` and `s = σ + i t`:
`Im (q^s + q^(1−s)) = (q^σ − q^(1−σ)) · sin(t log q)`. -/
@[blueprint "thm:walkangle-tree-im"]
theorem tree_im (q : ℝ) (hq : 0 < q) (s : ℂ) :
    ((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).im
      = (q ^ s.re - q ^ (1 - s.re)) * Real.sin (s.im * Real.log q) := by p2m_exact_reverting @P2MW.S_RH_WalkAngle_tree_im.solution

end RH.WalkAngle
