-- GENERATED statement from intake/raw/plans_2026-11-08/null_window/NullWindow.lean@a054f688 (lines 1-2651, 2663-2688; commit a054f688, the null-window route: the widening step at n from the absence of a critical null vector) :: RH.Connections.NullWindow.null_vector_of_failure
-- (intake copy intake/raw/plans_2026-11-08/null_window/NullWindow.lean; laid out at the pin as module Plans.Nov08.NullWindow = config preamble + lines 1-2651, 2663-2688 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit53 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_NullWindow_null_vector_of_failure
import Definitions.Def_RH_Connections_NullWindow
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Connections.NullWindow

section
open MeasureTheory Set RH.Thesis
open scoped ArithmeticFunction
variable {y : ℝ} {g h : ℝ → ℝ}
open Filter Topology

/-- If `PFLevel n` holds for `n ≥ 2` and some pole-free window `g` of level `n + 1` has `weilForm n g < 0`, there are a critical level `y*` with `n ≤ y* ≤ n + 1`, `PosAt n y*`, `¬ PosAt n y` for every `y > y*`, and a function `g*` with `IsNullVector n y* g*`. Proof path: riemannHypothesis_of_widen_core (the widening step at every `n ≥ 2` implies RH) — the null-window route on that door's hypothesis: the failure analysis of the step at `n`; widen_core_of_no_null_vector is its contrapositive. -/
@[blueprint "thm:rh-connections-nullwindow-null-vector-of-failure"]
theorem null_vector_of_failure {n : ℕ} (hn : 2 ≤ n) (hPF : RH.Thesis.Transfer.PFLevel (n : ℝ)) {g : ℝ → ℝ}
    (hg : IsWindow ((n : ℝ) + 1) g) (hgM : poleMoment g = 0) (hneg : weilForm n g < 0) :
    ∃ ystar : ℝ, (n : ℝ) ≤ ystar ∧ ystar ≤ (n : ℝ) + 1 ∧
      (∀ y, (n : ℝ) ≤ y → y ≤ ystar → PosAt n y) ∧ (∀ y, ystar < y → ¬ PosAt n y) ∧
      ∃ gs : ℝ → ℝ, IsNullVector n ystar gs ∧
        ∃ f : ℕ → ℝ → ℝ, (∀ j, IsWindow ystar (f j) ∧ poleMoment (f j) = 0) ∧
          Tendsto (fun j => ∫ w, (f j w - gs w) ^ 2) atTop (𝓝 0) ∧
          Tendsto (fun j => weilForm n (f j)) atTop (𝓝 0) := by p2m_exact_reverting @P2MW.S_RH_Connections_NullWindow_null_vector_of_failure.solution

end

end RH.Connections.NullWindow
