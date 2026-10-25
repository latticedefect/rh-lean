-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ForwardZeros.lean @ 677706748 :: BrandtBridge.Bridge.CMStrip.strip_zeros_light_up
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['isOpen_re_pos'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_strip_zeros_light_up.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_StripLevel_F_differentiableOn', 'RH_CMStrip_StripTarget_L_differentiableOn', 'RH_CMStrip_strip_tendsto', 'RH_Hurwitz_hurwitz_ne_zero_local'].
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Theorems.Thm_RH_CMStrip_StripLevel_F_differentiableOn
import Theorems.Thm_RH_CMStrip_StripTarget_L_differentiableOn
import Theorems.Thm_RH_CMStrip_strip_tendsto
import Theorems.Thm_RH_Hurwitz_hurwitz_ne_zero_local
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

-- ---- from ForwardZeros.lean
namespace RH

noncomputable section
open Filter Topology Complex

namespace CMStrip
open Hurwitz

variable {T : StripTarget}

/-- The open half plane `Re s > 0` is open. -/
private lemma isOpen_re_pos : IsOpen {s : ℂ | 0 < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

/-- **O5.2** Every zero of `T.L` in `Re s > ½` is lit by zeros of the levels, within any `ε`, frequently in `k`
(Hurwitz; `T.L` is not identically zero on the half-plane since `T.L 2 ≠ 0`, the hypothesis `hL2`; for an
L-function it holds because the Euler product converges at `2`). -/
theorem _root_.P2MW.S_RH_CMStrip_strip_zeros_light_up.solution (hL2 : T.L 2 ≠ 0) (levels : ℕ → StripLevel T) (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) (hLρ : T.L ρ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k in atTop, ∃ z, dist z ρ < ε ∧ (levels k).F z = 0 := by
  have hconv := strip_tendsto levels hc hq hNlog
  set r : ℝ := min ε (ρ.re - 1 / 2) with hr
  have hr0 : 0 < r := lt_min hε (by linarith)
  have hrε : r ≤ ε := min_le_left _ _
  have hrρ : r ≤ ρ.re - 1 / 2 := min_le_right _ _
  have hball : ∀ z ∈ Metric.ball ρ r, 1 / 2 < z.re := by
    intro z hz
    have hd : dist z ρ < r := hz
    have hre : |z.re - ρ.re| < r := by
      calc |z.re - ρ.re| = |(z - ρ).re| := by simp
        _ ≤ ‖z - ρ‖ := Complex.abs_re_le_norm _
        _ = dist z ρ := (dist_eq_norm z ρ).symm
        _ < r := hd
    obtain ⟨h1, _⟩ := abs_lt.mp hre
    linarith
  by_contra hnot
  rw [not_frequently] at hnot
  set U := Metric.ball ρ r
  have hU : IsOpen U := Metric.isOpen_ball
  have hUc : IsPreconnected U := (convex_ball ρ r).isPreconnected
  have hUH : U ⊆ {s : ℂ | 1 / 2 < s.re} := fun z hz => hball z hz
  have hF : ∀ k, DifferentiableOn ℂ (levels k).F U := fun k =>
    ((levels k).F_differentiableOn).mono (fun z hz => by
      simp only [Set.mem_ofPred_eq] at hz ⊢; linarith [hball z hz])
  have hFne : ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, (levels k).F z ≠ 0 := by
    intro K hKU _
    filter_upwards [hnot] with k hk z hz h0
    exact hk ⟨z, lt_of_lt_of_le (hKU hz) hrε, h0⟩
  have hconvU := hconv.mono hUH
  have hρU : ρ ∈ U := Metric.mem_ball_self hr0
  have hρ0 : 0 < ρ.re := by linarith
  have hLan : AnalyticOnNhd ℂ T.L {s : ℂ | 0 < s.re} :=
    T.L_differentiableOn.analyticOnNhd isOpen_re_pos
  have hLa : AnalyticAt ℂ T.L ρ := hLan ρ hρ0
  obtain ⟨z₁, hz₁U, hz₁⟩ : ∃ z₁ ∈ U, T.L z₁ ≠ 0 := by
    rcases hLa.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have h2 := hLan.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected (show ρ ∈ {s : ℂ | 0 < s.re} from hρ0) h
        (show (2 : ℂ) ∈ {s : ℂ | 0 < s.re} by simp)
      exact hL2 h2
    · obtain ⟨z₁, hz₁, hz₁U⟩ := (h.and (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hρU))).exists
      exact ⟨z₁, hz₁U, hz₁⟩
  exact hurwitz_ne_zero_local hU hUc hF hFne hconvU hz₁U hz₁ ρ hρU hLρ

end CMStrip

end

end RH
