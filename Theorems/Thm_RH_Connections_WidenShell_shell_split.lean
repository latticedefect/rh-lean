-- GENERATED statement from intake/raw/plans_2026-11-08/widen_shell/WidenShell.lean@50b52f6e (whole file; commit 50b52f6e, the shell route: the widening step at n ≥ 10^10 from the cross-term inequality) :: RH.Connections.WidenShell.shell_split
-- (intake copy intake/raw/plans_2026-11-08/widen_shell/WidenShell.lean; laid out at the pin as module Plans.Nov08.WidenShell = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit56 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_WidenShell_shell_split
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

/-- For `n ≥ 2`, every pole-free window `g` of level `n + 1` is `a + e` with `a` a pole-free window of level `n` and `e` a pole-free window of level `n + 1` vanishing on `|w| < log(n − ½)/2`. Proof path: riemannHypothesis_of_crossBound (the step at 3 ≤ n < 10^10 and the cross-term inequality above give RH) — the shell route on the widening step: the split of a window of level `n + 1` into a level-`n` part and a shell part. -/
@[blueprint "thm:rh-connections-widenshell-shell-split"]
theorem shell_split {n : ℕ} (hn : 2 ≤ n) {g : ℝ → ℝ} (hg : IsWindow ((n : ℝ) + 1) g) (hgM : poleMoment g = 0) :
    ∃ a e : ℝ → ℝ, IsWindow (n : ℝ) a ∧ poleMoment a = 0 ∧ IsWindow ((n : ℝ) + 1) e ∧ poleMoment e = 0 ∧
      (∀ w, |w| < Real.log ((n : ℝ) - 1 / 2) / 2 → e w = 0) ∧ ∀ w, g w = a w + e w := by p2m_exact_reverting @P2MW.S_RH_Connections_WidenShell_shell_split.solution

end

end RH.Connections.WidenShell
