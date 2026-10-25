-- GENERATED from new-physics/brandt_bridge/BrandtBridge/StripRow.lean @ 677706748 :: BrandtBridge.Bridge.CMStrip.StripTarget.a_zero
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_StripTarget_a_zero.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Definitions.Def_RH_BrandtProbe_RowFamily
import Definitions.Def_RH_BrandtProbe_DualRow
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Separation.GDelta
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UniformSpace.Defs

-- ---- from StripRow.lean
namespace RH

noncomputable section
open Filter Topology Complex Real Matrix

namespace CMStrip

/-- **`a 0 = 0`.** The coefficient at `0` of a strong target vanishes (derived from `theta_eq` and `f₀ = 0`). -/
lemma _root_.P2MW.S_RH_CMStrip_StripTarget_a_zero.solution (T : StripTarget) : T.a 0 = 0 := by
  have hsum1 := T.theta_eq 1 one_pos
  have hs1 : Summable (fun n : ℕ => T.a n * ((Real.exp (-π * n * 1) : ℝ) : ℂ)) := hsum1.summable
  have hs1' : Summable (fun n : ℕ => ‖T.a n * ((Real.exp (-π * n * 1) : ℝ) : ℂ)‖) := hs1.norm
  have hlim : Tendsto (fun τ : ℝ => ∑' n : ℕ, T.a n * ((Real.exp (-π * n * τ) : ℝ) : ℂ)) atTop
      (𝓝 (∑' n : ℕ, (if n = 0 then T.a 0 else 0))) := by
    refine tendsto_tsum_of_dominated_convergence hs1' (fun n => ?_) ?_
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        have h1 : Tendsto (fun τ : ℝ => Real.exp (-π * n * τ)) atTop (𝓝 0) := by
          apply Real.tendsto_exp_atBot.comp
          have : 0 < π * n := by positivity
          have h2 : Tendsto (fun τ : ℝ => (-(π * n)) * τ) atTop atBot :=
            tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos this)
          refine h2.congr (fun τ => ?_)
          ring
        have h3 := (Complex.continuous_ofReal.tendsto 0).comp h1
        have h4 := h3.const_mul (T.a n)
        simpa [Function.comp_def, Nat.pos_iff_ne_zero.mp hn] using h4
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with τ hτ n
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have : 0 ≤ π * n := by positivity
      nlinarith
  have hf : Tendsto T.pair.f atTop (𝓝 0) := by
    have h := T.pair.hf_top (-1)
    rw [T.strong.hf₀] at h
    have h2 : Tendsto (fun x : ℝ => x ^ (-1 : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (one_pos : (0 : ℝ) < 1)
    have := h.trans_tendsto h2
    simpa using this
  have hlim2 : Tendsto (fun τ : ℝ => ∑' n : ℕ, T.a n * ((Real.exp (-π * n * τ) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h6 : Tendsto (fun τ : ℝ => (6 : ℂ)⁻¹ * T.pair.f τ) atTop (𝓝 0) := by
      simpa using hf.const_mul ((6 : ℂ)⁻¹)
    refine h6.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    exact (T.theta_eq τ hτ).tsum_eq.symm
  have := tendsto_nhds_unique hlim hlim2
  simpa using this

end CMStrip

end

end RH
