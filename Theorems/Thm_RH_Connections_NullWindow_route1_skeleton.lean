-- GENERATED statement from intake/raw/plans_2026-11-08/null_window/NullWindow.lean@a054f688 (lines 1-2651, 2663-2688; commit a054f688, the null-window route: the widening step at n from the absence of a critical null vector) :: RH.Connections.NullWindow.route1_skeleton
-- (intake copy intake/raw/plans_2026-11-08/null_window/NullWindow.lean; laid out at the pin as module Plans.Nov08.NullWindow = config preamble + lines 1-2651, 2663-2688 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit53 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_NullWindow_route1_skeleton
import Definitions.Def_RH_Connections_NullWindow
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Connections.NullWindow

section
open MeasureTheory Set RH.Thesis
open scoped ArithmeticFunction
variable {y : ℝ} {g h : ℝ → ℝ}

/-- If Mathlib's `RiemannHypothesis` fails: there are `n ≥ 2` and a critical level `y*` in `[n, n + 1]` (`PosAt n y` for `n ≤ y < y*`, `¬ PosAt n y` for `y > y*`); and at any level `y` with `PosAt n y`, every pole-free window `g*` of level `y` with `weilForm n g* = 0` has `weilB n g* h = 0` for every pole-free window `h` of level `y`. Proof path: riemannHypothesis_of_widen_core (the widening step at every `n ≥ 2` implies RH) — the null-window route on that door's hypothesis: the critical level and the orthogonality together, the first two links of the route. -/
@[blueprint "thm:rh-connections-nullwindow-route1-skeleton"]
theorem route1_skeleton (hRH : ¬ _root_.RiemannHypothesis) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ ystar : ℝ, (n : ℝ) ≤ ystar ∧ ystar ≤ (n : ℝ) + 1 ∧
      (∀ y, (n : ℝ) ≤ y → y < ystar → PosAt n y) ∧ (∀ y, ystar < y → ¬ PosAt n y) ∧
      (∀ y, PosAt n y → ∀ gs, IsWindow y gs → poleMoment gs = 0 → weilForm n gs = 0 →
        ∀ h, IsWindow y h → poleMoment h = 0 → weilB n gs h = 0) := by p2m_exact_reverting @P2MW.S_RH_Connections_NullWindow_route1_skeleton.solution

end

end RH.Connections.NullWindow
