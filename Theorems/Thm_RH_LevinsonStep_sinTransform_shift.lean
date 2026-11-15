-- GENERATED statement from intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-13/levinson step: LevinsonStep) :: RH.LevinsonStep.sinTransform_shift
-- (intake copy intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean; laid out at the pin as module Plans.Nov13.LevinsonStep = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LevinsonStep_sinTransform_shift
import Definitions.Def_U63_LevinsonStep
import Definitions.Def_U63_OddPrimeTwo
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.LevinsonStep

section
open RH.Thesis MeasureTheory RH.OddPrimeTwo
open scoped ArithmeticFunction
variable {a b a' b' t : ℝ} {u v : ℝ → ℝ}

@[blueprint "thm:rh-levinsonstep-sintransform-shift"]
theorem sinTransform_shift (h : IsBump a b u) (t τ : ℝ) :
    sinTransform (shift t u) τ = Real.sin (τ * t) * cosTransform u τ + Real.cos (τ * t) * sinTransform u τ := by p2m_exact_reverting @P2MW.S_RH_LevinsonStep_sinTransform_shift.solution

end

end RH.LevinsonStep
