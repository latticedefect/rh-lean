-- GENERATED statement from intake/raw/plans_2026-11-10/route_doors/RouteDoors.lean@9e6d9f73 (whole file; commit 9e6d9f73, the doors of the null-window, rung, photon and band results) :: RH.Connections.NullWindow.Wire.riemannHypothesis_of_no_euler_lagrange_null_vector
-- (intake copy intake/raw/plans_2026-11-10/route_doors/RouteDoors.lean; laid out at the pin as module Plans.Nov10.RouteDoors = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit60 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_NullWindow_Wire_riemannHypothesis_of_no_euler_lagrange_null_vector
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
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Connections.NullWindow.Wire

section
open RH.Thesis RH.Connections.NullWindow

/-- Mathlib's `RiemannHypothesis` follows if no `n ≥ 2` has a critical level `y*` in `[n, n + 1]` (`PosAt n y` for `n ≤ y ≤ y*`, `¬ PosAt n y` for `y > y*`) carrying an even square-integrable `g*` vanishing outside `[−log y*/2, log y*/2]` with `∫ g*² = 1`, `poleMoment g* = 0`, `cosTransform g* ^ 2 * archKernel` integrable on `(0, ∞)`, `weilForm n g* = 0`, the weak Euler–Lagrange equation `weilB n g* h = 0` on every pole-free window `h` of level `y*`, and pole-free windows `f_j` of level `y*` converging to it in `L²` with `weilForm n f_j → 0`. Proof path: the null-window route — the object null_vector_euler_lagrange produces from a failure of RH; showing it cannot exist is the route's open input. -/
@[blueprint "thm:rh-connections-nullwindow-wire-riemannhypothesis-of-no-euler-lagrange-null-vector"]
theorem riemannHypothesis_of_no_euler_lagrange_null_vector
    (h : ¬ ∃ n : ℕ, 2 ≤ n ∧ ∃ ystar : ℝ, (n : ℝ) ≤ ystar ∧ ystar ≤ (n : ℝ) + 1 ∧
      (∀ y : ℝ, (n : ℝ) ≤ y → y ≤ ystar → PosAt n y) ∧ (∀ y : ℝ, ystar < y → ¬ PosAt n y) ∧
      ∃ gs : ℝ → ℝ, MeasureTheory.MemLp gs 2 MeasureTheory.volume ∧ (∀ w, gs (-w) = gs w) ∧
        (∀ w, Real.log ystar / 2 < |w| → gs w = 0) ∧ ∫ w, gs w ^ 2 = 1 ∧ poleMoment gs = 0 ∧
        MeasureTheory.IntegrableOn (fun τ => cosTransform gs τ ^ 2 * archKernel τ) (Set.Ioi 0) MeasureTheory.volume ∧
        weilForm (n : ℝ) gs = 0 ∧
        (∀ h : ℝ → ℝ, IsWindow ystar h → poleMoment h = 0 →
          MeasureTheory.IntegrableOn (fun τ => cosTransform gs τ * cosTransform h τ * archKernel τ) (Set.Ioi 0)
            MeasureTheory.volume ∧ weilB (n : ℝ) gs h = 0) ∧
        ∃ f : ℕ → ℝ → ℝ, (∀ j, IsWindow ystar (f j) ∧ poleMoment (f j) = 0) ∧
          Filter.Tendsto (fun j => ∫ w, (f j w - gs w) ^ 2) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun j => weilForm (n : ℝ) (f j)) Filter.atTop (nhds 0)) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Connections_NullWindow_Wire_riemannHypothesis_of_no_euler_lagrange_null_vector.solution

end

end RH.Connections.NullWindow.Wire
