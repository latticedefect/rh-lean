-- GENERATED statement from intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-13/levinson step: LevinsonStep) :: RH.LevinsonStep.weilS_shift
-- (intake copy intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean; laid out at the pin as module Plans.Nov13.LevinsonStep = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LevinsonStep_weilS_shift
import Definitions.Def_U63_LevinsonStep
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.LevinsonStep

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction
variable {a b a' b' t : ℝ} {u v : ℝ → ℝ}

/-- **The stationary Weil form is translation invariant.** Proof path: the level-`n` hypothesis can be used on every translate of
the level-`n` interval, which is what Levinson's step needs. -/
@[blueprint "thm:rh-levinsonstep-weils-shift"]
theorem weilS_shift (h : IsBump a b u) (t : ℝ) : weilS (shift t u) = weilS u := by p2m_exact_reverting @P2MW.S_RH_LevinsonStep_weilS_shift.solution

end

end RH.LevinsonStep
