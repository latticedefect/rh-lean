-- GENERATED statement from intake/raw/plans_2026-11-12/odd_prime_two/OddPrimeTwo.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/odd prime two: OddPrimeTwo) :: RH.OddPrimeTwo.deriv_zero_of_support
-- (intake copy intake/raw/plans_2026-11-12/odd_prime_two/OddPrimeTwo.lean; laid out at the pin as module Plans.Nov12.OddPrimeTwo = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OddPrimeTwo_deriv_zero_of_support
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.OddPrimeTwo

section
open MeasureTheory
open scoped ArithmeticFunction
variable {x : ℝ} {h : ℝ → ℝ}

/-- A function vanishing on `|w| > a` has derivative vanishing there. -/
@[blueprint "thm:rh-oddprimetwo-deriv-zero-of-support"]
theorem deriv_zero_of_support {f : ℝ → ℝ} {a : ℝ} (hf : ∀ w, a < |w| → f w = 0) (w : ℝ) (hw : a < |w|) :
    deriv f w = 0 := by p2m_exact_reverting @P2MW.S_RH_OddPrimeTwo_deriv_zero_of_support.solution

end

end RH.OddPrimeTwo
