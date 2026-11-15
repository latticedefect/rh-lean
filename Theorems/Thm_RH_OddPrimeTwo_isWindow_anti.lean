-- GENERATED statement from intake/raw/plans_2026-11-12/odd_prime_two/OddPrimeTwo.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/odd prime two: OddPrimeTwo) :: RH.OddPrimeTwo.isWindow_anti
-- (intake copy intake/raw/plans_2026-11-12/odd_prime_two/OddPrimeTwo.lean; laid out at the pin as module Plans.Nov12.OddPrimeTwo = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OddPrimeTwo_isWindow_anti
import Definitions.Def_U63_OddPrimeTwo
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.OddPrimeTwo

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction
variable {x : ℝ} {g : ℝ → ℝ}

/-- **The antiderivative of an odd window is an even window at the same level**, with derivative `g`. Proof path: every
odd test function is `h′` for an even window `h`, which carries the odd sector into the thesis's even framework. -/
@[blueprint "thm:rh-oddprimetwo-iswindow-anti"]
theorem isWindow_anti (hg : IsOddWindow x g) : IsWindow x (anti x g) := by p2m_exact_reverting @P2MW.S_RH_OddPrimeTwo_isWindow_anti.solution

end

end RH.OddPrimeTwo
