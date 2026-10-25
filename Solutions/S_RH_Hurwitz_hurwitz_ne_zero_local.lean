-- GENERATED from new-physics/brandt_bridge/BrandtBridge/Hurwitz.lean @ 677706748 :: BrandtBridge.Bridge.Hurwitz.hurwitz_ne_zero_local
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_Hurwitz_hurwitz_ne_zero_local.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Operations
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Extr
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
import Mathlib.Topology.Closure
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.UniformSpace.UniformConvergence

-- ---- from Hurwitz.lean
namespace RH

noncomputable section
open Filter Topology Metric

namespace Hurwitz

/-- **Hurwitz's theorem, local form.** It is enough that each compact part of `U` is eventually zero-free for
the `F_k`; zeros that escape to infinity, such as the levels' high zeros, do not count. -/
theorem _root_.P2MW.S_RH_Hurwitz_hurwitz_ne_zero_local.solution {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ k, DifferentiableOn ℂ (F k) U)
    (hFne : ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, F k z ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F f atTop U)
    {z₁ : ℂ} (hz₁ : z₁ ∈ U) (hf₁ : f z₁ ≠ 0) :
    ∀ z ∈ U, f z ≠ 0 := by
  have hfd : DifferentiableOn ℂ f U := hconv.differentiableOn (Eventually.of_forall hF) hU
  have hfa : AnalyticOnNhd ℂ f U := hfd.analyticOnNhd hU
  intro z₀ hz₀ hf₀
  -- the zeros of `f` are isolated at `z₀`
  have hiso : ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0 := by
    rcases (hfa z₀ hz₀).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have hfreq : ∃ᶠ z in 𝓝[≠] z₀, f z = 0 :=
        (h.filter_mono nhdsWithin_le_nhds).frequently
      exact hf₁ (hfa.eqOn_zero_of_preconnected_of_frequently_eq_zero hUc hz₀ hfreq hz₁)
    · exact h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hiso
  obtain ⟨δ, hδ, hδf⟩ := hiso
  set r := min ε δ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrε : r < ε := by
    have := min_le_left ε δ; rw [hr]; linarith
  have hrδ : r < δ := by
    have := min_le_right ε δ; rw [hr]; linarith
  have hcb : closedBall z₀ r ⊆ U := (closedBall_subset_ball hrε).trans hball
  -- `f ≠ 0` on the circle, so `|f| ≥ m > 0` there
  have hsph : ∀ z ∈ sphere z₀ r, f z ≠ 0 := by
    intro z hz
    have hd : dist z z₀ = r := mem_sphere.mp hz
    refine hδf (by rw [hd]; exact hrδ) ?_
    intro h
    rw [Set.mem_singleton_iff.mp h, dist_self] at hd
    linarith
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere z₀ r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr0.le)
    ((hfd.mono (sphere_subset_closedBall.trans hcb)).continuousOn.norm)
  set m := ‖f w‖ with hmdef
  have hm : 0 < m := norm_pos_iff.mpr (hsph w hw)
  -- uniform convergence on the closed disc
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hconv _ hcb
    (isCompact_closedBall z₀ r)
  obtain ⟨k, hk, hne⟩ := ((Metric.tendstoUniformlyOn_iff.mp hunif (m / 2) (by positivity)).and
    (hFne _ hcb (isCompact_closedBall z₀ r))).exists
  have hsk : ∀ z ∈ sphere z₀ r, m / 2 ≤ ‖F k z‖ := by
    intro z hz
    have h1 := hk z (sphere_subset_closedBall hz)
    have hmz : m ≤ ‖f z‖ := hmin hz
    rw [dist_eq_norm] at h1
    linarith [norm_sub_norm_le (f z) (F k z)]
  have hck : ‖F k z₀‖ < m / 2 := by
    have h1 := hk z₀ (mem_closedBall_self hr0.le)
    rwa [hf₀, dist_eq_norm, zero_sub, norm_neg] at h1
  -- maximum modulus for `1/F_k` on the disc
  have hdiff : DiffContOnCl ℂ (fun z => (F k z)⁻¹) (ball z₀ r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z₀ hr0.ne']
    exact ((hF k).mono hcb).inv (fun z hz => hne z hz)
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff (C := 2 / m)
    (by
      rw [frontier_ball z₀ hr0.ne']
      intro z hz
      have h1 := hsk z hz
      have hpos : 0 < ‖F k z‖ := by linarith
      rw [norm_inv, inv_le_comm₀ hpos (by positivity), inv_div]
      exact h1)
    (subset_closure (mem_ball_self hr0))
  have hpos0 : 0 < ‖F k z₀‖ := norm_pos_iff.mpr (hne z₀ (mem_closedBall_self hr0.le))
  rw [norm_inv, inv_le_comm₀ hpos0 (by positivity), inv_div] at hmax
  linarith

end Hurwitz

end

end RH
