-- GENERATED statement from intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean@f404361 (namespace RH.Thesis.Fib) :: RH.Thesis.Fib.zeta_ne_zero_of_golden_induction
-- (intake copy intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean; laid out at the pin as module Plans.Oct31.GoldenLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit13 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Fib_zeta_ne_zero_of_golden_induction
import Definitions.Def_RH_Thesis_Fib_PFLevel
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Order.Filter.Basic

namespace RH.Thesis.Fib

open RH.Thesis MeasureTheory Filter

/-- **The leaf from the golden induction.** -/
@[blueprint "thm:thesis-fib-zeta-ne-zero-of-golden-induction"]
theorem zeta_ne_zero_of_golden_induction {x₀ : ℝ} (hx₀ : 1 < x₀) (hbase : PFLevel x₀)
    (hstep : ∀ x : ℝ, x₀ ≤ x → PFLevel x → PFLevel (x ^ Real.goldenRatio)) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_Fib_zeta_ne_zero_of_golden_induction.solution

end RH.Thesis.Fib
