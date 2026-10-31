-- GENERATED statement from intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean@f404361 (namespace RH.Thesis.Fib) :: RH.Thesis.Fib.moment_shrink
-- (intake copy intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean; laid out at the pin as module Plans.Oct31.GoldenLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit13 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Fib_moment_shrink
import Definitions.Def_RH_Thesis_Fib_Moment
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Order.Filter.Basic

namespace RH.Thesis.Fib

open RH.Thesis MeasureTheory Filter

/-- **The golden shrink moves every moment by `1/φ`.** -/
@[blueprint "thm:thesis-fib-moment-shrink"]
lemma moment_shrink (c : ℝ) (g : ℝ → ℝ) :
    moment c (fun w => g (Real.goldenRatio * w)) = Real.goldenRatio⁻¹ * moment (c / Real.goldenRatio) g := by p2m_exact_reverting @P2MW.S_RH_Thesis_Fib_moment_shrink.solution

end RH.Thesis.Fib
