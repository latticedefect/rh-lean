-- GENERATED statement from intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-13/levinson step: LevinsonStep) :: RH.LevinsonStep.weilS_eq_weilForm
-- (intake copy intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean; laid out at the pin as module Plans.Nov13.LevinsonStep = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LevinsonStep_weilS_eq_weilForm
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

/-- **On an even window the stationary form is the `weilForm`.** Proof path: stationary positivity at every length gives
the stability hypothesis, hence RH. -/
@[blueprint "thm:rh-levinsonstep-weils-eq-weilform"]
theorem weilS_eq_weilForm {x : ℝ} (hx : 0 < x) {g : ℝ → ℝ} (hg : IsWindow x g) : weilS g = weilForm x g := by p2m_exact_reverting @P2MW.S_RH_LevinsonStep_weilS_eq_weilForm.solution

end

end RH.LevinsonStep
