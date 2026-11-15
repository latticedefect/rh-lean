-- GENERATED statement from intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-13/levinson step: LevinsonStep) :: RH.LevinsonStep.weilS_quad
-- (intake copy intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean; laid out at the pin as module Plans.Nov13.LevinsonStep = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LevinsonStep_weilS_quad
import Definitions.Def_U63_LevinsonStep
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.LevinsonStep

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction
variable {a b a' b' t : ℝ} {u v : ℝ → ℝ}

/-- **The stationary form is quadratic along every line**: `W(u + t v) = (1 − t) W(u) + (t² − t) W(v) + t W(u + v)`. -/
@[blueprint "thm:rh-levinsonstep-weils-quad"]
theorem weilS_quad (hu : IsBump a b u) (hv : IsBump a b v) (t : ℝ) :
    weilS (fun w => u w + t * v w) = (1 - t) * weilS u + (t ^ 2 - t) * weilS v + t * weilS (fun w => u w + v w) := by p2m_exact_reverting @P2MW.S_RH_LevinsonStep_weilS_quad.solution

end

end RH.LevinsonStep
