-- GENERATED definitions from intake/raw/plans_2026-11-08/widen_shell/WidenShell.lean@50b52f6e (whole file; commit 50b52f6e, the shell route: the widening step at n ≥ 10^10 from the cross-term inequality) :: RH.Connections.WidenShell.ShellWindow, RH.Connections.WidenShell.CrossBound
-- (intake copy intake/raw/plans_2026-11-08/widen_shell/WidenShell.lean; laid out at the pin as module Plans.Nov08.WidenShell = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit56 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Connections_NullWindow
import Definitions.Def_RH_Connections_NullWindow
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

namespace RH.Connections.WidenShell

section
open MeasureTheory Set RH.Thesis
open scoped ArithmeticFunction
open RH.Connections.NullWindow

/-- A **shell window at step `n`**: a photon-free window of level `n + 1` vanishing on `|w| < log(n − ½)/2`. -/
def ShellWindow (n : ℕ) (e : ℝ → ℝ) : Prop :=
  IsWindow ((n : ℝ) + 1) e ∧ poleMoment e = 0 ∧ ∀ w, |w| < Real.log ((n : ℝ) - 1 / 2) / 2 → e w = 0

end

end RH.Connections.WidenShell

namespace RH.Connections.WidenShell

section
open MeasureTheory Set RH.Thesis
open scoped ArithmeticFunction
open RH.Connections.NullWindow

/-- **The cross-term inequality at step `n`**: every photon-free level-`n` window `a` and shell window `e` have
`B_n(a, e)² ≤ W_n(a) W_n(e)`. -/
def CrossBound (n : ℕ) : Prop :=
  ∀ a e : ℝ → ℝ, IsWindow (n : ℝ) a → poleMoment a = 0 → ShellWindow n e →
    weilB (n : ℝ) a e ^ 2 ≤ weilForm (n : ℝ) a * weilForm (n : ℝ) e

end

end RH.Connections.WidenShell
