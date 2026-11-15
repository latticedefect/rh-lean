-- GENERATED statement from intake/raw/plans_2026-11-12/odd_prime_two/OddPrimeTwo.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/odd prime two: OddPrimeTwo) :: RH.OddPrimeTwo.tau_sq_mul_sq
-- (intake copy intake/raw/plans_2026-11-12/odd_prime_two/OddPrimeTwo.lean; laid out at the pin as module Plans.Nov12.OddPrimeTwo = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OddPrimeTwo_tau_sq_mul_sq
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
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

/-- **The polarization identity**: `τ² C_h² = ½ (C_h² + C_{h″}² − C_{h+h″}²)`. Every `τ²`-weighted integral of `C_h²` becomes three
integrals over even windows, so the odd sector uses only the thesis's even facts. -/
@[blueprint "thm:rh-oddprimetwo-tau-sq-mul-sq"]
theorem tau_sq_mul_sq (hh : IsWindow x h) (τ : ℝ) :
    τ ^ 2 * cosTransform h τ ^ 2 = (cosTransform h τ ^ 2 + cosTransform (deriv (deriv h)) τ ^ 2
      - cosTransform (fun w => h w + deriv (deriv h) w) τ ^ 2) / 2 := by p2m_exact_reverting @P2MW.S_RH_OddPrimeTwo_tau_sq_mul_sq.solution

end

end RH.OddPrimeTwo
