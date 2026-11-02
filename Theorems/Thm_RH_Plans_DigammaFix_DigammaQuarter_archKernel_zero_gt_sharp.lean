-- GENERATED statement from intake/raw/plans_2026-11-02/digamma_fix/DigammaQuarter.lean@6b0a461e (whole file; digamma_fix, commit 6b0a461e) :: RH.Plans.DigammaFix.DigammaQuarter.archKernel_zero_gt_sharp
-- (intake copy intake/raw/plans_2026-11-02/digamma_fix/DigammaQuarter.lean; laid out at the pin as module Plans.Nov02.DigammaQuarter = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DigammaFix_DigammaQuarter_archKernel_zero_gt_sharp
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Plans.DigammaFix.DigammaQuarter

section
open Complex

/-- **Sharper lower bound:** `−5.381 < k(0)` (sealed: `−5.39`; true `−5.3722`). -/
@[blueprint "thm:rh-plans-digammafix-digammaquarter-archkernel-zero-gt-sharp"]
theorem archKernel_zero_gt_sharp : (-5.381 : ℝ) < RH.Thesis.archKernel 0 := by p2m_exact_reverting @P2MW.S_RH_Plans_DigammaFix_DigammaQuarter_archKernel_zero_gt_sharp.solution

end

end RH.Plans.DigammaFix.DigammaQuarter
