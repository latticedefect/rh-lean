-- GENERATED statement from intake/raw/plans_2026-11-08/null_window/NullWindow.lean@a054f688 (lines 1-2651, 2663-2688; commit a054f688, the null-window route: the widening step at n from the absence of a critical null vector) :: RH.Connections.NullWindow.posAt_critical
-- (intake copy intake/raw/plans_2026-11-08/null_window/NullWindow.lean; laid out at the pin as module Plans.Nov08.NullWindow = config preamble + lines 1-2651, 2663-2688 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit53 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_NullWindow_posAt_critical
import Definitions.Def_RH_Connections_NullWindow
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

/-- For `n ≥ 2` and `y* ≥ n`: if `PosAt n n` and `PosAt n y` for every `y` with `n ≤ y < y*`, then `PosAt n y*`. Proof path: riemannHypothesis_of_widen_core (the widening step at every `n ≥ 2` implies RH) — the null-window route on that door's hypothesis: positivity below the critical level and at `n` gives positivity at the critical level itself, by dilating a window of level `y*` to a lower level and correcting its pole moment. -/
@[blueprint "thm:rh-connections-nullwindow-posat-critical"]
theorem posAt_critical {n : ℕ} (hn : 2 ≤ n) {ystar : ℝ} (hle : (n : ℝ) ≤ ystar) (hPF : PosAt n n)
    (hbelow : ∀ y, (n : ℝ) ≤ y → y < ystar → PosAt n y) : PosAt n ystar := by p2m_exact_reverting @P2MW.S_RH_Connections_NullWindow_posAt_critical.solution

end

end RH.Connections.NullWindow
