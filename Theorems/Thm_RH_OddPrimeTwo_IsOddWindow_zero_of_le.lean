-- GENERATED statement from intake/raw/plans_2026-11-12/odd_prime_two/OddPrimeTwo.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/odd prime two: OddPrimeTwo) :: RH.OddPrimeTwo.IsOddWindow.zero_of_le
-- (intake copy intake/raw/plans_2026-11-12/odd_prime_two/OddPrimeTwo.lean; laid out at the pin as module Plans.Nov12.OddPrimeTwo = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OddPrimeTwo_IsOddWindow_zero_of_le
import Definitions.Def_U63_OddPrimeTwo
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.OddPrimeTwo

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction
variable {x : ℝ} {g : ℝ → ℝ}

/-- An odd window vanishes on `|w| ≥ a` (continuity at the edge). -/
@[blueprint "thm:rh-oddprimetwo-isoddwindow-zero-of-le"]
theorem IsOddWindow.zero_of_le (hg : IsOddWindow x g) {w : ℝ} (hw : Real.log x / 2 ≤ |w|) : g w = 0 := by p2m_exact_reverting @P2MW.S_RH_OddPrimeTwo_IsOddWindow_zero_of_le.solution

end

end RH.OddPrimeTwo
