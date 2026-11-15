-- GENERATED statement from intake/raw/plans_2026-11-12/odd_prime_two/OddPrimeTwo.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/odd prime two: OddPrimeTwo) :: RH.OddPrimeTwo.integral_symm_odd
-- (intake copy intake/raw/plans_2026-11-12/odd_prime_two/OddPrimeTwo.lean; laid out at the pin as module Plans.Nov12.OddPrimeTwo = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OddPrimeTwo_integral_symm_odd
import Definitions.Def_U63_OddPrimeTwo
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.OddPrimeTwo

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction
variable {x : ℝ} {g : ℝ → ℝ}

/-- `∫_{−a}^{a} g = 0` for an odd `g`. -/
@[blueprint "thm:rh-oddprimetwo-integral-symm-odd"]
theorem integral_symm_odd (hg : IsOddWindow x g) (a : ℝ) : ∫ t in (-a)..a, g t = 0 := by p2m_exact_reverting @P2MW.S_RH_OddPrimeTwo_integral_symm_odd.solution

end

end RH.OddPrimeTwo
