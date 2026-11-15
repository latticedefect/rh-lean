-- GENERATED statement from intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-13/levinson step: LevinsonStep) :: RH.LevinsonStep.sinTransform_od
-- (intake copy intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean; laid out at the pin as module Plans.Nov13.LevinsonStep = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LevinsonStep_sinTransform_od
import Definitions.Def_U63_LevinsonStep
import Definitions.Def_U63_OddPrimeTwo
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.LevinsonStep

section
open RH.Thesis MeasureTheory RH.OddPrimeTwo
open scoped ArithmeticFunction
variable {a b a' b' t : ℝ} {u v : ℝ → ℝ}

@[blueprint "thm:rh-levinsonstep-sintransform-od"]
theorem sinTransform_od (h : IsBump a b u) (τ : ℝ) :
    sinTransform (fun w => (u w - u (-w)) / 2) τ = sinTransform u τ := by p2m_exact_reverting @P2MW.S_RH_LevinsonStep_sinTransform_od.solution

end

end RH.LevinsonStep
