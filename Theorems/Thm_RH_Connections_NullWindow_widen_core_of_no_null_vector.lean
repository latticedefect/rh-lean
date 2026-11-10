-- GENERATED statement from intake/raw/plans_2026-11-08/null_window/NullWindow.lean@a054f688 (lines 1-2651, 2663-2688; commit a054f688, the null-window route: the widening step at n from the absence of a critical null vector) :: RH.Connections.NullWindow.widen_core_of_no_null_vector
-- (intake copy intake/raw/plans_2026-11-08/null_window/NullWindow.lean; laid out at the pin as module Plans.Nov08.NullWindow = config preamble + lines 1-2651, 2663-2688 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit53 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_NullWindow_widen_core_of_no_null_vector
import Definitions.Def_RH_Connections_NullWindow
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Connections.NullWindow

section
open MeasureTheory Set RH.Thesis
open scoped ArithmeticFunction
variable {y : ℝ} {g h : ℝ → ℝ}
open Filter Topology

/-- The widening step at `n` from the absence of a critical null vector: for a natural number `n ≥ 2` with `PFLevel n`, if no level `y*` with `n ≤ y* ≤ n + 1`, `PosAt n y*` and `¬ PosAt n y` for every `y > y*` has a function `g*` with `IsNullVector n y* g*`, then `0 ≤ weilForm n g` for every window `g` of level `n + 1` with zero pole moment. Proof path: riemannHypothesis_of_widen_core (the widening step at every `n ≥ 2` implies RH) — that door's hypothesis at `n`, reduced to the absence of a null vector of `weilForm n` at a critical level; the null-window door applies it. -/
@[blueprint "thm:rh-connections-nullwindow-widen-core-of-no-null-vector"]
theorem widen_core_of_no_null_vector (n : ℕ) (hn : 2 ≤ n) (h : RH.Thesis.Transfer.PFLevel (n : ℝ))
    (hno : ∀ ystar : ℝ, (n : ℝ) ≤ ystar → ystar ≤ (n : ℝ) + 1 → PosAt n ystar →
      (∀ y, ystar < y → ¬ PosAt n y) → ∀ gs : ℝ → ℝ, ¬ IsNullVector n ystar gs) :
    ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g := by p2m_exact_reverting @P2MW.S_RH_Connections_NullWindow_widen_core_of_no_null_vector.solution

end

end RH.Connections.NullWindow
