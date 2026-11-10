-- GENERATED statement from intake/raw/plans_2026-11-08/widen_shell/WidenShell.lean@50b52f6e (whole file; commit 50b52f6e, the shell route: the widening step at n ≥ 10^10 from the cross-term inequality) :: RH.Connections.WidenShell.widen_core_of_crossBound
-- (intake copy intake/raw/plans_2026-11-08/widen_shell/WidenShell.lean; laid out at the pin as module Plans.Nov08.WidenShell = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit56 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_WidenShell_widen_core_of_crossBound
import Definitions.Def_RH_Connections_WidenShell
import Definitions.Def_RH_Thesis_Transfer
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

/-- The widening step at `n ≥ 10¹⁰` from the cross-term inequality: for a natural number `n` with `10 ^ 10 ≤ n`, `PFLevel n` and `CrossBound n`, `0 ≤ weilForm n g` for every window `g` of level `n + 1` with zero pole moment. Proof path: riemannHypothesis_of_widen_core (the widening step at every `n ≥ 2` implies RH) — that door's hypothesis at `n ≥ 10¹⁰`, reduced to the cross-term inequality between the level-`n` windows and the shell windows; the shell door applies it. -/
@[blueprint "thm:rh-connections-widenshell-widen-core-of-crossbound"]
theorem widen_core_of_crossBound (n : ℕ) (hn : 10 ^ 10 ≤ n) (h : RH.Thesis.Transfer.PFLevel (n : ℝ))
    (hC : CrossBound n) (g : ℝ → ℝ) (hg : IsWindow ((n : ℝ) + 1) g) (hgM : poleMoment g = 0) :
    0 ≤ weilForm (n : ℝ) g := by p2m_exact_reverting @P2MW.S_RH_Connections_WidenShell_widen_core_of_crossBound.solution

end

end RH.Connections.WidenShell
