-- GENERATED statement from intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-13/levinson step: LevinsonStep) :: RH.LevinsonStep.weilS_sector
-- (intake copy intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean; laid out at the pin as module Plans.Nov13.LevinsonStep = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LevinsonStep_weilS_sector
import Definitions.Def_U63_LevinsonStep
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.LevinsonStep

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction
variable {a b a' b' t : ℝ} {u v : ℝ → ℝ}

/-- **The stationary form splits into the even and the odd sector**: `W(u) = W(u_even) + W(u_odd)` for `u` supported in
`[−c, c]`. Proof path: stationary positivity at one level is the even positivity together with the odd sector. -/
@[blueprint "thm:rh-levinsonstep-weils-sector"]
theorem weilS_sector {c : ℝ} (h : IsBump (-c) c u) :
    weilS u = weilS (fun w => (u w + u (-w)) / 2) + weilS (fun w => (u w - u (-w)) / 2) := by p2m_exact_reverting @P2MW.S_RH_LevinsonStep_weilS_sector.solution

end

end RH.LevinsonStep
