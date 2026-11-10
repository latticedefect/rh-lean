-- GENERATED statement from intake/raw/plans_2026-11-08/widen_shell/WidenShell.lean@50b52f6e (whole file; commit 50b52f6e, the shell route: the widening step at n ≥ 10^10 from the cross-term inequality) :: RH.Connections.WidenShell.posAt_succ_iff_crossBound_of_shell
-- (intake copy intake/raw/plans_2026-11-08/widen_shell/WidenShell.lean; laid out at the pin as module Plans.Nov08.WidenShell = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit56 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_WidenShell_posAt_succ_iff_crossBound_of_shell
import Definitions.Def_RH_Connections_NullWindow
import Definitions.Def_RH_Connections_WidenShell
import Definitions.Def_RH_Connections_NullWindow
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Connections.WidenShell

section
open MeasureTheory Set RH.Thesis
open scoped ArithmeticFunction
open RH.Connections.NullWindow

/-- For `n ≥ 2` with `PFLevel n` and `0 ≤ weilForm n e` on every shell window at step `n`: `PosAt n (n + 1) ↔ CrossBound n`. Proof path: riemannHypothesis_of_crossBound (the step at 3 ≤ n < 10^10 and the cross-term inequality above give RH) — the shell route on the widening step: the step at `n` restated as `weilB n a e ^ 2 ≤ weilForm n a * weilForm n e`. -/
@[blueprint "thm:rh-connections-widenshell-posat-succ-iff-crossbound-of-shell"]
theorem posAt_succ_iff_crossBound_of_shell {n : ℕ} (hn : 2 ≤ n) (hPF : RH.Thesis.Transfer.PFLevel (n : ℝ))
    (hS : ∀ e, ShellWindow n e → 0 ≤ weilForm (n : ℝ) e) : PosAt (n : ℝ) ((n : ℝ) + 1) ↔ CrossBound n := by p2m_exact_reverting @P2MW.S_RH_Connections_WidenShell_posAt_succ_iff_crossBound_of_shell.solution

end

end RH.Connections.WidenShell
