-- GENERATED statement from intake/raw/plans_2026-11-08/null_window/NullWindow.lean@a054f688 (lines 1-2651, 2663-2688; commit a054f688, the null-window route: the widening step at n from the absence of a critical null vector) :: RH.Connections.NullWindow.null_vector_critical
-- (intake copy intake/raw/plans_2026-11-08/null_window/NullWindow.lean; laid out at the pin as module Plans.Nov08.NullWindow = config preamble + lines 1-2651, 2663-2688 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit53 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_NullWindow_null_vector_critical
import Definitions.Def_RH_Connections_NullWindow
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Connections.NullWindow

section
open MeasureTheory Set RH.Thesis
open scoped ArithmeticFunction
variable {y : ℝ} {g h : ℝ → ℝ}
open Filter Topology

/-- If Mathlib's `RiemannHypothesis` fails, there are `n ≥ 2`, a critical level `y*` in `[n, n + 1]` (`PosAt n y` for `n ≤ y ≤ y*`, `¬ PosAt n y` for `y > y*`), and an even square-integrable `g*` vanishing outside `[−log y*/2, log y*/2]` with `∫ g*² = 1`, `poleMoment g* = 0`, `cosTransform g* ^ 2 * archKernel` integrable on `(0, ∞)` and `weilForm n g* = 0`, the `L²` limit of pole-free windows `f_j` of level `y*` with `weilForm n f_j → 0`. Proof path: riemannHypothesis_of_widen_core (the widening step at every `n ≥ 2` implies RH) — the null-window route on that door's hypothesis: the null window at the critical level, in the closure of the windows. -/
@[blueprint "thm:rh-connections-nullwindow-null-vector-critical"]
theorem null_vector_critical (hRH : ¬ _root_.RiemannHypothesis) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ ystar : ℝ, (n : ℝ) ≤ ystar ∧ ystar ≤ (n : ℝ) + 1 ∧
      (∀ y, (n : ℝ) ≤ y → y ≤ ystar → PosAt n y) ∧ (∀ y, ystar < y → ¬ PosAt n y) ∧
      ∃ gs : ℝ → ℝ, MemLp gs 2 volume ∧ (∀ w, gs (-w) = gs w) ∧
        (∀ w, Real.log ystar / 2 < |w| → gs w = 0) ∧ ∫ w, gs w ^ 2 = 1 ∧ poleMoment gs = 0 ∧
        IntegrableOn (fun τ => cosTransform gs τ ^ 2 * archKernel τ) (Ioi 0) ∧ weilForm n gs = 0 ∧
        ∃ f : ℕ → ℝ → ℝ, (∀ j, IsWindow ystar (f j) ∧ poleMoment (f j) = 0) ∧
          Tendsto (fun j => ∫ w, (f j w - gs w) ^ 2) atTop (𝓝 0) ∧
          Tendsto (fun j => weilForm n (f j)) atTop (𝓝 0) := by p2m_exact_reverting @P2MW.S_RH_Connections_NullWindow_null_vector_critical.solution

end

end RH.Connections.NullWindow
