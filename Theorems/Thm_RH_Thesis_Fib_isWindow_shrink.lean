-- GENERATED statement from intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean@f404361 (namespace RH.Thesis.Fib) :: RH.Thesis.Fib.isWindow_shrink
-- (intake copy intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean; laid out at the pin as module Plans.Oct31.GoldenLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit13 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Fib_isWindow_shrink
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Order.Filter.Basic

namespace RH.Thesis.Fib

open RH.Thesis MeasureTheory Filter

/-- Shrinking a level-`x^φ` window by `φ` gives a level-`x` window. -/
@[blueprint "thm:thesis-fib-iswindow-shrink"]
lemma isWindow_shrink {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow (x ^ Real.goldenRatio) g) :
    IsWindow x (fun w => g (Real.goldenRatio * w)) := by p2m_exact_reverting @P2MW.S_RH_Thesis_Fib_isWindow_shrink.solution

end RH.Thesis.Fib
