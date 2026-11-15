-- GENERATED statement from intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-13/levinson step: LevinsonStep) :: RH.LevinsonStep.stability_of_statPos
-- (intake copy intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean; laid out at the pin as module Plans.Nov13.LevinsonStep = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LevinsonStep_stability_of_statPos
import Definitions.Def_U63_LevinsonStep
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.LevinsonStep

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction
variable {a b a' b' t : ℝ} {u v : ℝ → ℝ}

/-- Stationary positivity at every length gives the stability hypothesis. -/
@[blueprint "thm:rh-levinsonstep-stability-of-statpos"]
theorem stability_of_statPos (h : ∀ L : ℝ, 0 < L → StatPos L) : StabilityHypothesis := by p2m_exact_reverting @P2MW.S_RH_LevinsonStep_stability_of_statPos.solution

end

end RH.LevinsonStep
