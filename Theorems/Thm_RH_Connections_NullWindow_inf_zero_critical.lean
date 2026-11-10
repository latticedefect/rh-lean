-- GENERATED statement from intake/raw/plans_2026-11-08/null_window/NullWindow.lean@a054f688 (lines 1-2651, 2663-2688; commit a054f688, the null-window route: the widening step at n from the absence of a critical null vector) :: RH.Connections.NullWindow.inf_zero_critical
-- (intake copy intake/raw/plans_2026-11-08/null_window/NullWindow.lean; laid out at the pin as module Plans.Nov08.NullWindow = config preamble + lines 1-2651, 2663-2688 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit53 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_NullWindow_inf_zero_critical
import Definitions.Def_RH_Connections_NullWindow
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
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
variable {f φ : ℝ → ℝ}

/-- For `n ≥ 2` and `y* ≥ n` with `¬ PosAt n y` for every `y > y*`: for every `c₀ > 0` there is a pole-free window `h` of level `y*` with `weilForm n h < c₀ ∫ h²`. Proof path: riemannHypothesis_of_widen_core (the widening step at every `n ≥ 2` implies RH) — the null-window route on that door's hypothesis: the infimum of the Rayleigh quotient at the critical level is `0`, since a gap would pass up to a higher level by dilation. -/
@[blueprint "thm:rh-connections-nullwindow-inf-zero-critical"]
theorem inf_zero_critical {n : ℕ} (hn : 2 ≤ n) {ystar : ℝ} (hle : (n : ℝ) ≤ ystar)
    (hfail : ∀ y, ystar < y → ¬ PosAt n y) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ h : ℝ → ℝ, IsWindow ystar h ∧ poleMoment h = 0 ∧ weilForm n h < c₀ * ∫ w, h w ^ 2 := by p2m_exact_reverting @P2MW.S_RH_Connections_NullWindow_inf_zero_critical.solution

end

end RH.Connections.NullWindow
