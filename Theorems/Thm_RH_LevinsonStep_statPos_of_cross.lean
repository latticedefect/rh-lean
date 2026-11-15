-- GENERATED statement from intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-13/levinson step: LevinsonStep) :: RH.LevinsonStep.statPos_of_cross
-- (intake copy intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean; laid out at the pin as module Plans.Nov13.LevinsonStep = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LevinsonStep_statPos_of_cross
import Definitions.Def_U63_LevinsonStep
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.LevinsonStep

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction
variable {a b a' b' t : ℝ} {u v : ℝ → ℝ}

/-- **Levinson's step.** If the two copies overlap (`L' − L < L`), positivity at length `L` and the cross Cauchy–Schwarz
inequality give positivity at length `L'`. Proof path: the widening step, with the level-`L` hypothesis used on both copies. -/
@[blueprint "thm:rh-levinsonstep-statpos-of-cross"]
theorem statPos_of_cross {L L' : ℝ} (h2 : L' - L < L) (hL : StatPos L) (hc : Cross L L') : StatPos L' := by p2m_exact_reverting @P2MW.S_RH_LevinsonStep_statPos_of_cross.solution

end

end RH.LevinsonStep
