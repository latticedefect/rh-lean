-- GENERATED statement from intake/raw/plans_2026-11-03/attack_curves/Rankin.lean@28098772 (whole file; commit 28098772, Rankin closure and weil_rh_of_hodge (RH for curves from a Hodge hypothesis)) :: RH.AttackCurves.re_div_one_sub_gt
-- (intake copy intake/raw/plans_2026-11-03/attack_curves/Rankin.lean; laid out at the pin as module Plans.Nov03.Rankin = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_AttackCurves_re_div_one_sub_gt
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.AttackCurves

section

/-- If ‖w‖ < 1 then -1/2 < Re(w/(1-w)). -/
@[blueprint "thm:rh-attackcurves-re-div-one-sub-gt"]
lemma re_div_one_sub_gt {w : ℂ} (hw : ‖w‖ < 1) : -(1/2:ℝ) < (w / (1 - w)).re := by p2m_exact_reverting @P2MW.S_RH_AttackCurves_re_div_one_sub_gt.solution

end

end RH.AttackCurves
