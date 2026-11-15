-- GENERATED statement from intake/raw/plans_2026-11-12/odd_prime_two/OddPrimeTwo.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/odd prime two: OddPrimeTwo) :: RH.OddPrimeTwo.autocorr_polar
-- (intake copy intake/raw/plans_2026-11-12/odd_prime_two/OddPrimeTwo.lean; laid out at the pin as module Plans.Nov12.OddPrimeTwo = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OddPrimeTwo_autocorr_polar
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.OddPrimeTwo

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction
variable {x : ℝ} {h : ℝ → ℝ}

/-- `A_h + A_{h″} − A_{h+h″} = 2 A_{h′}`: the bilinearity of the autocorrelation and the two integrations by parts. -/
@[blueprint "thm:rh-oddprimetwo-autocorr-polar"]
theorem autocorr_polar (hh : IsWindow x h) (t : ℝ) :
    autocorr h t + autocorr (deriv (deriv h)) t - autocorr (fun w => h w + deriv (deriv h) w) t
      = 2 * autocorr (deriv h) t := by p2m_exact_reverting @P2MW.S_RH_OddPrimeTwo_autocorr_polar.solution

end

end RH.OddPrimeTwo
