-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_walk_angle.md §3
-- (Tom: "add it", the self-adjoint + no-Siegel-zero mechanism); statement only, by sorry.
-- Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import P2M.Util
import Solutions.S_RH_WalkAngle_tree_real_iff
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Real

namespace RH.WalkAngle

/-- **Real eigenvalues live on the line or on the real axis.** For `q > 1`, `q^s + q^(1−s)` is real if and only if
`Re s = 1/2` or `sin(Im s · log q) = 0` (the real axis, up to the period `2π i / log q`). A self-adjoint operator has real
eigenvalues, so its spectral parameters lie on the line or on the real axis. -/
@[blueprint "thm:walkangle-tree-real-iff"]
theorem tree_real_iff (q : ℝ) (hq : 1 < q) (s : ℂ) :
    ((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).im = 0 ↔ s.re = 1 / 2 ∨ Real.sin (s.im * Real.log q) = 0 := by p2m_exact_reverting @P2MW.S_RH_WalkAngle_tree_real_iff.solution

end RH.WalkAngle
