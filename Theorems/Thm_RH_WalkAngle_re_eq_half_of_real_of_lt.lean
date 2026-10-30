-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_walk_angle.md §3
-- (Tom: "add it", the self-adjoint + no-Siegel-zero mechanism); statement only, by sorry.
-- Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import P2M.Util
import Solutions.S_RH_WalkAngle_re_eq_half_of_real_of_lt
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Real

namespace RH.WalkAngle

/-- **Self-adjoint plus no Siegel-type zero gives the line.** For `q > 1`: if `q^s + q^(1−s)` is real (an eigenvalue of
a self-adjoint operator) and strictly inside the Ramanujan band, `‖q^s + q^(1−s)‖ < 2√q`, then `Re s = 1/2`. Off the
line a real eigenvalue has `|λ| ≥ 2√q`: the only way to leave the line is a real (Siegel-type) zero outside the band. -/
@[blueprint "thm:walkangle-re-eq-half-of-real-of-lt"]
theorem re_eq_half_of_real_of_lt (q : ℝ) (hq : 1 < q) (s : ℂ)
    (hreal : ((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).im = 0)
    (hlt : ‖(q : ℂ) ^ s + (q : ℂ) ^ (1 - s)‖ < 2 * √q) : s.re = 1 / 2 := by p2m_exact_reverting @P2MW.S_RH_WalkAngle_re_eq_half_of_real_of_lt.solution

end RH.WalkAngle
