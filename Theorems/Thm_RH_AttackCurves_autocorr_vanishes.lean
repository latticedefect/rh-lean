-- GENERATED statement from intake/raw/plans_2026-11-03/attack_curves/Rankin.lean@28098772 (whole file; commit 28098772, Rankin closure and weil_rh_of_hodge (RH for curves from a Hodge hypothesis)) :: RH.AttackCurves.autocorr_vanishes
-- (intake copy intake/raw/plans_2026-11-03/attack_curves/Rankin.lean; laid out at the pin as module Plans.Nov03.Rankin = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_AttackCurves_autocorr_vanishes
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.AttackCurves

section

/-- If `g w = 0` whenever `|w| > a` and `|t| > 2a`, then `∫ g(w)·g(w+t) dw = 0`. -/
@[blueprint "thm:rh-attackcurves-autocorr-vanishes"]
theorem autocorr_vanishes {g : ℝ → ℝ} {a : ℝ} (hg : ∀ w, a < |w| → g w = 0) {t : ℝ}
    (ht : 2 * a < |t|) : ∫ w, g w * g (w + t) = 0 := by p2m_exact_reverting @P2MW.S_RH_AttackCurves_autocorr_vanishes.solution

end

end RH.AttackCurves
