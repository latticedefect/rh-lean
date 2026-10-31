-- GENERATED statement from intake/raw/plans_2026-10-31/band/Band.lean@bb583e9 (namespaces RH.Thesis.CC and RH.Thesis.CC.Band) :: RH.Thesis.CC.archKernel_zero_gt2
-- (intake copy intake/raw/plans_2026-10-31/band/Band.lean; laid out at the pin as module Plans.Oct31.Band = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_archKernel_zero_gt2
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Thesis.CC

open RH.Thesis
open MeasureTheory Set
open RH.Thesis MeasureTheory Real
variable {g : ℝ → ℝ} {a : ℝ}
variable {x : ℝ}
open RH.Thesis MeasureTheory Real
open RH.Thesis
open RH.Thesis MeasureTheory Real Set
open RH.Thesis MeasureTheory Real Set
open scoped ArithmeticFunction
open RH.Thesis

/-- `k(0) > −5.39` (true value `−5.3722`). -/
@[blueprint "thm:thesis-cc-archkernel-zero-gt2"]
theorem archKernel_zero_gt2 : (-5.39 : ℝ) < archKernel 0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_archKernel_zero_gt2.solution

end RH.Thesis.CC
