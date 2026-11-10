-- GENERATED statement from intake/raw/plans_2026-11-08/null_window/NullWindow.lean@a054f688 (lines 1-2651, 2663-2688; commit a054f688, the null-window route: the widening step at n from the absence of a critical null vector) :: RH.Connections.NullWindow.critical_level_of
-- (intake copy intake/raw/plans_2026-11-08/null_window/NullWindow.lean; laid out at the pin as module Plans.Nov08.NullWindow = config preamble + lines 1-2651, 2663-2688 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit53 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_NullWindow_critical_level_of
import Definitions.Def_RH_Connections_NullWindow
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Connections.NullWindow

section
open MeasureTheory Set RH.Thesis
open scoped ArithmeticFunction
variable {y : ℝ} {g h : ℝ → ℝ}

/-- If the Weil form at level `n ≥ 2` is nonnegative on pole-free windows of level `n` (`PosAt n n`) and some pole-free window `g` of level `n + 1` has `weilForm n g < 0`, there is a critical level `y*` with `n ≤ y* ≤ n + 1`, `PosAt n y` for every `y` with `n ≤ y < y*`, and `¬ PosAt n y` for every `y > y*`. Proof path: riemannHypothesis_of_widen_core (the widening step at every `n ≥ 2` implies RH) — the null-window route on that door's hypothesis: where the step at `n` fails, the failure has a first level. -/
@[blueprint "thm:rh-connections-nullwindow-critical-level-of"]
theorem critical_level_of {n : ℕ} (hn : 2 ≤ n) (hPF : PosAt n n) {g : ℝ → ℝ} (hg : IsWindow ((n : ℝ) + 1) g)
    (hgM : poleMoment g = 0) (hneg : weilForm n g < 0) :
    ∃ ystar : ℝ, (n : ℝ) ≤ ystar ∧ ystar ≤ (n : ℝ) + 1 ∧
      (∀ y, (n : ℝ) ≤ y → y < ystar → PosAt n y) ∧ (∀ y, ystar < y → ¬ PosAt n y) := by p2m_exact_reverting @P2MW.S_RH_Connections_NullWindow_critical_level_of.solution

end

end RH.Connections.NullWindow
