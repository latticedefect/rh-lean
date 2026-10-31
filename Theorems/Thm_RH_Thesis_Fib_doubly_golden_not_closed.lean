-- GENERATED statement from intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean@f404361 (namespace RH.Thesis.Fib) :: RH.Thesis.Fib.doubly_golden_not_closed
-- (intake copy intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean; laid out at the pin as module Plans.Oct31.GoldenLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit13 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Fib_doubly_golden_not_closed
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Order.Filter.Basic

namespace RH.Thesis.Fib

open MeasureTheory Filter

/-- **The doubly golden rate set is not closed under the step.** -/
@[blueprint "thm:thesis-fib-doubly-golden-not-closed"]
theorem doubly_golden_not_closed :
    (1 / Real.goldenRatio) / Real.goldenRatio ∉ ({1, 1 / Real.goldenRatio} : Set ℝ) := by p2m_exact_reverting @P2MW.S_RH_Thesis_Fib_doubly_golden_not_closed.solution

end RH.Thesis.Fib
