-- GENERATED statement from intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean@f404361 (namespace RH.Thesis.Fib) :: RH.Thesis.Fib.primeComb_dilate
-- (intake copy intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean; laid out at the pin as module Plans.Oct31.GoldenLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit13 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Fib_primeComb_dilate
import Definitions.Def_RH_Thesis_Fib_Comb
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic

namespace RH.Thesis.Fib

open RH.Thesis MeasureTheory Filter

/-- **The comb of a stretched window** puts the primes at `log n / λ`. -/
@[blueprint "thm:thesis-fib-primecomb-dilate"]
theorem primeComb_dilate (h : ℝ → ℝ) {lam : ℝ} (hl : 0 < lam) (y : ℝ) :
    primeComb y (fun w => h (w / lam)) = lam * combAt lam y h := by p2m_exact_reverting @P2MW.S_RH_Thesis_Fib_primeComb_dilate.solution

end RH.Thesis.Fib
