-- GENERATED statement from intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-13/levinson step: LevinsonStep) :: RH.LevinsonStep.IsBump.od_window
-- (intake copy intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean; laid out at the pin as module Plans.Nov13.LevinsonStep = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LevinsonStep_IsBump_od_window
import Definitions.Def_U63_LevinsonStep
import Definitions.Def_U63_OddPrimeTwo
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Complex.Exponential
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

/-- The odd part of a smooth function supported in `[a, b]` is an odd window. -/
@[blueprint "thm:rh-levinsonstep-isbump-od-window"]
theorem IsBump.od_window (h : IsBump a b u) :
    IsOddWindow (Real.exp (2 * max |a| |b|)) (fun w => (u w - u (-w)) / 2) := by p2m_exact_reverting @P2MW.S_RH_LevinsonStep_IsBump_od_window.solution

end

end RH.LevinsonStep
