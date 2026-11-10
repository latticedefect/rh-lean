-- GENERATED statement from intake/raw/plans_2026-11-08/widen_shell/WidenShell.lean@50b52f6e (whole file; commit 50b52f6e, the shell route: the widening step at n ≥ 10^10 from the cross-term inequality) :: RH.Connections.WidenShell.posAt_of_crossBound_split
-- (intake copy intake/raw/plans_2026-11-08/widen_shell/WidenShell.lean; laid out at the pin as module Plans.Nov08.WidenShell = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit56 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_WidenShell_posAt_of_crossBound_split
import Definitions.Def_RH_Connections_NullWindow
import Definitions.Def_RH_Connections_WidenShell
import Definitions.Def_RH_Connections_NullWindow
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Connections.WidenShell

section
open MeasureTheory Set RH.Thesis
open scoped ArithmeticFunction
open RH.Connections.NullWindow

/-- For `n ≥ 2`: if every pole-free window of level `n + 1` splits into a pole-free level-`n` part and a shell part, `PFLevel n` holds, `0 ≤ weilForm n e` on every shell window, and `CrossBound n` holds, then `PosAt n (n + 1)`. Proof path: riemannHypothesis_of_crossBound (the step at 3 ≤ n < 10^10 and the cross-term inequality above give RH) — the shell route on the widening step: the cross-term inequality is sufficient for the step, given the split and the two self-terms. -/
@[blueprint "thm:rh-connections-widenshell-posat-of-crossbound-split"]
theorem posAt_of_crossBound_split {n : ℕ} (hn : 2 ≤ n)
    (hsplit : ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      ∃ a e : ℝ → ℝ, IsWindow (n : ℝ) a ∧ poleMoment a = 0 ∧ IsWindow ((n : ℝ) + 1) e ∧ poleMoment e = 0 ∧
        (∀ w, |w| < Real.log ((n : ℝ) - 1 / 2) / 2 → e w = 0) ∧ ∀ w, g w = a w + e w)
    (hPF : RH.Thesis.Transfer.PFLevel (n : ℝ)) (hS : ∀ e, ShellWindow n e → 0 ≤ weilForm (n : ℝ) e)
    (hC : CrossBound n) : PosAt (n : ℝ) ((n : ℝ) + 1) := by p2m_exact_reverting @P2MW.S_RH_Connections_WidenShell_posAt_of_crossBound_split.solution

end

end RH.Connections.WidenShell
