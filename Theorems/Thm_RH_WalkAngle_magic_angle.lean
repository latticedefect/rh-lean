-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_walk_angle.md
-- (Tom: "lean please", on the walk-angle reading of the Ramanujan gap); statement only, by sorry.
-- Not generated: there is no source declaration; the plan holds the scratch proof compiled at 0df444a.
import Architect
import P2M.Util
import Solutions.S_RH_WalkAngle_magic_angle
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Real

namespace RH.WalkAngle

/-- **q = 2, the magic angle.** With `θₘ = arccos(1/√3)`, `tan(θₘ − π/4) = (√2 − 1)²`, the q = 2 gap. -/
@[blueprint "thm:walkangle-magic-angle"]
theorem magic_angle : Real.tan (Real.arccos (1 / √3) - π / 4) = (√2 - 1) ^ 2 := by p2m_exact_reverting @P2MW.S_RH_WalkAngle_magic_angle.solution

end RH.WalkAngle
