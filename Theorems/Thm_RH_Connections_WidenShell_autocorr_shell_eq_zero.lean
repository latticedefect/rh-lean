-- GENERATED statement from intake/raw/plans_2026-11-08/widen_shell/WidenShell.lean@50b52f6e (whole file; commit 50b52f6e, the shell route: the widening step at n ≥ 10^10 from the cross-term inequality) :: RH.Connections.WidenShell.autocorr_shell_eq_zero
-- (intake copy intake/raw/plans_2026-11-08/widen_shell/WidenShell.lean; laid out at the pin as module Plans.Nov08.WidenShell = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit56 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_WidenShell_autocorr_shell_eq_zero
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Connections.WidenShell

section
open MeasureTheory Set RH.Thesis
open scoped ArithmeticFunction

/-- A function vanishing off `r ≤ |w| ≤ R` has `autocorr g u = 0` for every `u` with `R − r < u < 2r`. Proof path: riemannHypothesis_of_crossBound (the step at 3 ≤ n < 10^10 and the cross-term inequality above give RH) — the shell route on the widening step: why the prime comb of a shell window has one term. -/
@[blueprint "thm:rh-connections-widenshell-autocorr-shell-eq-zero"]
lemma autocorr_shell_eq_zero {r R : ℝ} {g : ℝ → ℝ} (hin : ∀ w, |w| < r → g w = 0)
    (hout : ∀ w, R < |w| → g w = 0) {u : ℝ} (h1 : R - r < u) (h2 : u < 2 * r) : autocorr g u = 0 := by p2m_exact_reverting @P2MW.S_RH_Connections_WidenShell_autocorr_shell_eq_zero.solution

end

end RH.Connections.WidenShell
