-- GENERATED statement from intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-13/levinson step: LevinsonStep) :: RH.LevinsonStep.nonneg_add_of_cross
-- (intake copy intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean; laid out at the pin as module Plans.Nov13.LevinsonStep = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LevinsonStep_nonneg_add_of_cross
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.LevinsonStep

section
open MeasureTheory
open scoped ArithmeticFunction
variable {a b a' b' t : ℝ} {u v : ℝ → ℝ}

/-- Two nonnegative numbers and a cross term bounded by Cauchy–Schwarz give a nonnegative sum of squares. -/
@[blueprint "thm:rh-levinsonstep-nonneg-add-of-cross"]
theorem nonneg_add_of_cross {qa qb B : ℝ} (ha : 0 ≤ qa) (hb : 0 ≤ qb) (h : B ^ 2 ≤ qa * qb) :
    0 ≤ qa + 2 * B + qb := by p2m_exact_reverting @P2MW.S_RH_LevinsonStep_nonneg_add_of_cross.solution

end

end RH.LevinsonStep
