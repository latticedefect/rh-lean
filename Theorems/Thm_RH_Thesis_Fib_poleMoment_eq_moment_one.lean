-- GENERATED statement from intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean@f404361 (namespace RH.Thesis.Fib) :: RH.Thesis.Fib.poleMoment_eq_moment_one
-- (intake copy intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean; laid out at the pin as module Plans.Oct31.GoldenLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit13 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Fib_poleMoment_eq_moment_one
import Definitions.Def_RH_Thesis_Fib_Moment
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic

namespace RH.Thesis.Fib

open RH.Thesis MeasureTheory Filter

@[blueprint "thm:thesis-fib-polemoment-eq-moment-one"]
theorem poleMoment_eq_moment_one (h : ℝ → ℝ) : poleMoment h = moment 1 h := by p2m_exact_reverting @P2MW.S_RH_Thesis_Fib_poleMoment_eq_moment_one.solution

end RH.Thesis.Fib
