-- GENERATED statement from intake/raw/plans_2026-11-08/widen_shell/WidenShell.lean@50b52f6e (whole file; commit 50b52f6e, the shell route: the widening step at n ≥ 10^10 from the cross-term inequality) :: RH.Connections.WidenShell.shell_nonneg
-- (intake copy intake/raw/plans_2026-11-08/widen_shell/WidenShell.lean; laid out at the pin as module Plans.Nov08.WidenShell = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit56 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_WidenShell_shell_nonneg
import Definitions.Def_RH_Connections_WidenShell
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Connections.WidenShell

section
open MeasureTheory Set RH.Thesis
open scoped ArithmeticFunction
open RH.Connections.NullWindow

/-- For `n ≥ 10^10`, `0 ≤ weilForm n e` for every shell window `e` at step `n` (`ShellWindow n e`). Proof path: riemannHypothesis_of_crossBound (the step at 3 ≤ n < 10^10 and the cross-term inequality above give RH) — the shell route on the widening step: the shell's self-term is nonnegative, so only its coupling to level `n` is left. -/
@[blueprint "thm:rh-connections-widenshell-shell-nonneg"]
theorem shell_nonneg {n : ℕ} (hn : 10 ^ 10 ≤ n) {e : ℝ → ℝ} (he : ShellWindow n e) : 0 ≤ weilForm (n : ℝ) e := by p2m_exact_reverting @P2MW.S_RH_Connections_WidenShell_shell_nonneg.solution

end

end RH.Connections.WidenShell
