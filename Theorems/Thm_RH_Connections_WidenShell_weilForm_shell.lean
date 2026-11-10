-- GENERATED statement from intake/raw/plans_2026-11-08/widen_shell/WidenShell.lean@50b52f6e (whole file; commit 50b52f6e, the shell route: the widening step at n ≥ 10^10 from the cross-term inequality) :: RH.Connections.WidenShell.weilForm_shell
-- (intake copy intake/raw/plans_2026-11-08/widen_shell/WidenShell.lean; laid out at the pin as module Plans.Nov08.WidenShell = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit56 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_WidenShell_weilForm_shell
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

namespace RH.Connections.WidenShell

section
open MeasureTheory Set RH.Thesis
open scoped ArithmeticFunction

/-- For `n ≥ 2` and a pole-free window `e` vanishing off `r ≤ |w| ≤ R` with `0 < r ≤ R`, `R − r < log 2`, `log(n − 1) < 2r`, and every cutoff `T ≥ 2`: `(−5.39 + ½ log(T/2) − ½ log(T/2) · T · 2(R − r)/π − 2Λ(n)/√n) ∫ e² ≤ weilForm n e`. Proof path: riemannHypothesis_of_crossBound (the step at 3 ≤ n < 10^10 and the cross-term inequality above give RH) — the shell route on the widening step: the Weil form of a shell window, bounded below by the archimedean kernel above the cutoff and the one prime term. -/
@[blueprint "thm:rh-connections-widenshell-weilform-shell"]
theorem weilForm_shell {n : ℕ} (hn : 2 ≤ n) {y r R : ℝ} {e : ℝ → ℝ} (he : IsWindow y e)
    (heM : poleMoment e = 0) (hr : 0 < r) (hrR : r ≤ R) (hin : ∀ w, |w| < r → e w = 0)
    (hout : ∀ w, R < |w| → e w = 0) (hw : R - r < Real.log 2) (hlow : Real.log ((n : ℝ) - 1) < 2 * r)
    {T : ℝ} (hT : 2 ≤ T) :
    (-5.39 + (1 / 2) * Real.log (T / 2) - (1 / 2) * Real.log (T / 2) * T * (2 * (R - r)) / Real.pi
        - 2 * (Λ n / Real.sqrt (n : ℝ))) * ∫ w, e w ^ 2 ≤ weilForm (n : ℝ) e := by p2m_exact_reverting @P2MW.S_RH_Connections_WidenShell_weilForm_shell.solution

end

end RH.Connections.WidenShell
