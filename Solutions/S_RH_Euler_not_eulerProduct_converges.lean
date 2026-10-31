-- GENERATED from intake/raw/plans_2026-10-31/euler/EulerRefutation.lean@f93f170 (namespace EulerProbe, renamed RH.Euler) :: EulerProbe.not_eulerProduct_converges
-- (intake copy intake/raw/plans_2026-10-31/euler/EulerRefutation.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.EulerRefutation = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Euler_not_eulerProduct_converges.solution`;
-- 2 inline helper(s) kept `private` in their source namespaces: ['tendsto_sum_inv_primesBelow', 'tendsto_prod_zero'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit12.json (gen.py --units unit12).
-- Renaming: namespace `EulerProbe` -> `RH.Euler`, namespace `ZetaPoleDoor` -> `RH.DeepRH`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Range
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Notation
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

section

/-!

Re-proof of `dag/plans/2026-10-29_closing_shot.md` §16's `not_eulerProduct_converges`, whose full text was never saved in
the repository. On real `σ ∈ (1/2, 1]` the partial Euler products are `≤ exp(−Σ_{p<N} 1/p) → 0`; a locally uniform limit
on `Re s > 1/2` is holomorphic, vanishes on that interval, hence everywhere (identity theorem); but at `s = 2` the limit
is `ζ(2)⁻¹ ≠ 0`. So `RH.Shot.zeta_ne_zero_of_eulerProduct_converges` and `RH.Hurwitz.riemannHypothesis_of_zeroFree_limit`
fed the plain stages are vacuous; the pole-corrected stages are the von Koch bound. Checked through the Lean LSP at the
pin: `[propext, Classical.choice, Quot.sound]`. Intake (not built).
-/

open Filter Topology

namespace RH.Euler

private lemma tendsto_sum_inv_primesBelow :
    Tendsto (fun N : ℕ => ∑ p ∈ N.primesBelow, (1 : ℝ) / p) atTop atTop := by
  have h := (not_summable_iff_tendsto_nat_atTop_of_nonneg (f := {p | Nat.Prime p}.indicator fun n : ℕ => (1 : ℝ) / n)
    (fun n => Set.indicator_nonneg (fun n _ => by positivity) n)).mp not_summable_one_div_on_primes
  refine h.congr (fun N => ?_)
  rw [Nat.primesBelow, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  simp [Set.indicator_apply]

private lemma tendsto_prod_zero {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-(σ : ℂ)))) atTop (𝓝 0) := by
  have hreal : ∀ N : ℕ, ∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-(σ : ℂ)))
      = ((∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-σ)) : ℝ) : ℂ) := by
    intro N
    push_cast
    apply Finset.prod_congr rfl
    intro p _
    rw [Complex.ofReal_cpow (Nat.cast_nonneg p)]
    push_cast; ring_nf
  have hbound : ∀ N : ℕ, 0 ≤ ∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-σ)) ∧
      ∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-σ)) ≤ Real.exp (-∑ p ∈ N.primesBelow, (1 : ℝ) / p) := by
    intro N
    have hterm : ∀ p ∈ N.primesBelow, 0 ≤ 1 - (p : ℝ) ^ (-σ) ∧ (p : ℝ) ^ (-σ) ≥ 1 / p := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
      have hp1 : (1 : ℝ) ≤ p := by linarith
      constructor
      · have : (p : ℝ) ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
        linarith
      · have h1 : (p : ℝ) ^ (-1 : ℝ) ≤ (p : ℝ) ^ (-σ) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
        rw [Real.rpow_neg_one] at h1
        simpa [one_div] using h1
    refine ⟨Finset.prod_nonneg (fun p hp => (hterm p hp).1), ?_⟩
    calc ∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-σ))
        ≤ ∏ p ∈ N.primesBelow, Real.exp (-(1 / (p : ℝ))) := by
          apply Finset.prod_le_prod (fun p hp => (hterm p hp).1)
          intro p hp
          calc 1 - (p : ℝ) ^ (-σ) ≤ 1 - 1 / p := by linarith [(hterm p hp).2]
            _ ≤ Real.exp (-(1 / (p : ℝ))) := by
              have := Real.add_one_le_exp (-(1 / (p : ℝ))); linarith
      _ = Real.exp (-∑ p ∈ N.primesBelow, (1 : ℝ) / p) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
  have hlim : Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-σ))) atTop (𝓝 0) := by
    have he : Tendsto (fun N : ℕ => Real.exp (-∑ p ∈ N.primesBelow, (1 : ℝ) / p)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_sum_inv_primesBelow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun N => (hbound N).1) (fun N => (hbound N).2)
  refine (tendsto_congr hreal).mpr ?_
  have := (Complex.continuous_ofReal.tendsto 0).comp hlim
  rw [Complex.ofReal_zero] at this
  exact this

/-- **The plain Lee–Yang stages cannot feed the Hurwitz door.** -/
theorem _root_.P2MW.S_RH_Euler_not_eulerProduct_converges.solution (g : ℂ → ℂ) :
    ¬ TendstoLocallyUniformlyOn (fun (N : ℕ) (s : ℂ) => ∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-s)))
      g atTop {s : ℂ | 1 / 2 < s.re} := by
  intro h
  set U : Set ℂ := {s : ℂ | 1 / 2 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt (1 / 2)).isPreconnected
  have hdiff : DifferentiableOn ℂ g U := by
    refine h.differentiableOn (Eventually.of_forall fun N => ?_) hUo
    intro s _
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.fun_finsetProd
    intro p hp
    have hp0 : (p : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.prime_of_mem_primesBelow hp).ne_zero
    exact (differentiableAt_const _).sub ((differentiableAt_id.neg).const_cpow (Or.inl hp0))
  have hlimit : ∀ s ∈ U, Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-s))) atTop (𝓝 (g s)) :=
    fun s hs => h.tendsto_at hs
  have hzero : ∀ σ : ℝ, 1 / 2 < σ → σ ≤ 1 → g σ = 0 := by
    intro σ h1 h2
    exact tendsto_nhds_unique (hlimit σ (by simpa [hU] using h1)) (tendsto_prod_zero (by linarith) h2)
  have hz0 : ((3 / 4 : ℝ) : ℂ) ∈ U := by simp [hU]; norm_num
  have hfreq : ∃ᶠ z in 𝓝[≠] ((3 / 4 : ℝ) : ℂ), g z = 0 := by
    let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) / 8
    have ht0 : Tendsto t atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 8
      simpa [t] using this
    have htpos : ∀ n, 0 < t n := fun n => by positivity
    have htle : ∀ n, t n ≤ 1 / 8 := fun n => by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      simp only [t]; linarith
    let u : ℕ → ℂ := fun n => ((3 / 4 + t n : ℝ) : ℂ)
    have hu : Tendsto u atTop (𝓝[≠] ((3 / 4 : ℝ) : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have h1 : Tendsto (fun n => (3 / 4 : ℝ) + t n) atTop (𝓝 (3 / 4 + 0)) := tendsto_const_nhds.add ht0
        rw [add_zero] at h1
        exact (Complex.continuous_ofReal.tendsto _).comp h1
      · exact Eventually.of_forall fun n => by
          simp only [u, Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_inj]
          linarith [htpos n]
    refine hu.frequently (Frequently.of_forall fun n => ?_)
    exact hzero _ (by linarith [htpos n]) (by linarith [htle n])
  have hall := (hdiff.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_frequently_eq_zero hUc hz0 hfreq
  have h2U : (2 : ℂ) ∈ U := by simp [hU]; norm_num
  have hz2 : Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-(2 : ℂ)))) atTop
      (𝓝 (riemannZeta 2)⁻¹) := by
    have := (riemannZeta_eulerProduct (s := 2) (by norm_num)).inv₀ (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
    simpa [Finset.prod_inv_distrib] using this
  have hg2 : g 2 = (riemannZeta 2)⁻¹ := tendsto_nhds_unique (hlimit 2 h2U) hz2
  have : g 2 = 0 := hall h2U
  rw [hg2] at this
  exact inv_ne_zero (riemannZeta_ne_zero_of_one_lt_re (by norm_num)) this

end RH.Euler

end
