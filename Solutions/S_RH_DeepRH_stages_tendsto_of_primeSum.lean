-- GENERATED from intake/raw/plans_2026-10-31/deeprh/DeepRHPrime.lean@138fc3b (namespace ZetaPoleDoor, renamed RH.DeepRH, and namespace RH.DeepRH) :: RH.DeepRH.stages_tendsto_of_primeSum
-- (intake copy intake/raw/plans_2026-10-31/deeprh/DeepRHPrime.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.DeepRHPrime = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_DeepRH_stages_tendsto_of_primeSum.solution`;
-- 5 inline helper(s) kept `private` in their source namespaces: ['norm_cpow_lt_one', 'one_sub_mem_slitPlane', 'stage_eq_exp', 'continuousOn_tail', 'continuousOn_primeSum'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: ['Def_RH_DeepRH_PrimeSum'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit12.json (gen.py --units unit12).
-- Renaming: namespace `EulerProbe` -> `RH.Euler`, namespace `ZetaPoleDoor` -> `RH.DeepRH`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_DeepRH_PrimeSum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Range
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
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
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

section

open Complex Filter Topology MeasureTheory Set

namespace RH.DeepRH
open Complex Filter Topology

private lemma norm_cpow_lt_one {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) : ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos]
  simp only [Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

private lemma one_sub_mem_slitPlane {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - (p : ℂ) ^ (-s) ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have h := norm_cpow_lt_one hp hs
  have := Complex.re_le_norm ((p : ℂ) ^ (-s))
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private lemma stage_eq_exp (E : ℕ → ℂ → ℂ) (N : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (∏ p ∈ N.primesBelow, (1 - ((p : ℕ) : ℂ) ^ (-s))) * Complex.exp (E N s)
      = Complex.exp ((∑ n ∈ Finset.range N, tailTerm n s) - (primeSum N s - E N s)) := by
  have hne : ∀ p ∈ N.primesBelow, 1 - ((p : ℕ) : ℂ) ^ (-s) ≠ 0 := by
    intro p hp h
    have h1 := norm_cpow_lt_one (Nat.prime_of_mem_primesBelow hp) hs
    rw [show ((p : ℕ) : ℂ) ^ (-s) = 1 by linear_combination -h] at h1
    simp at h1
  have hprod : ∏ p ∈ N.primesBelow, (1 - ((p : ℕ) : ℂ) ^ (-s))
      = Complex.exp (∑ p ∈ N.primesBelow, Complex.log (1 - ((p : ℕ) : ℂ) ^ (-s))) := by
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl fun p hp => (Complex.exp_log (hne p hp)).symm
  have htail : ∑ n ∈ Finset.range N, tailTerm n s
      = ∑ p ∈ N.primesBelow, (Complex.log (1 - ((p : ℕ) : ℂ) ^ (-s)) + ((p : ℕ) : ℂ) ^ (-s)) := by
    rw [Nat.primesBelow, Finset.sum_filter]; rfl
  rw [hprod, ← Complex.exp_add, htail, primeSum, Finset.sum_add_distrib]
  congr 1; ring

private lemma continuousOn_tail (N : ℕ) : ContinuousOn (fun s => ∑ n ∈ Finset.range N, tailTerm n s) {s : ℂ | 1 / 2 < s.re} := by
  apply continuousOn_finsetSum
  intro n _
  unfold tailTerm
  split_ifs with hp
  · have hc : ContinuousOn (fun s : ℂ => (n : ℂ) ^ (-s)) {s : ℂ | 1 / 2 < s.re} :=
      (continuous_const.cpow continuous_neg (fun _ => Or.inl (by exact_mod_cast hp.pos))).continuousOn
    refine ContinuousOn.add ?_ hc
    refine ContinuousOn.clog (continuousOn_const.sub hc) ?_
    intro s hs
    exact one_sub_mem_slitPlane hp (by have : 1 / 2 < s.re := hs; linarith)
  · exact continuousOn_const

private lemma continuousOn_primeSum (N : ℕ) : ContinuousOn (primeSum N) {s : ℂ | 1 / 2 < s.re} := by
  unfold primeSum
  apply continuousOn_finsetSum
  intro p hp
  exact (continuous_const.cpow continuous_neg
    (fun _ => Or.inl (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).pos))).continuousOn

theorem _root_.P2MW.S_RH_DeepRH_stages_tendsto_of_primeSum.solution (E : ℕ → ℂ → ℂ) (hEc : ∀ N, ContinuousOn (E N) {s : ℂ | 1 / 2 < s.re})
    (D : ℂ → ℂ) (hD : TendstoLocallyUniformlyOn (fun N s => primeSum N s - E N s) D atTop {s : ℂ | 1 / 2 < s.re})
    (T : ℂ → ℂ) (hT : TendstoLocallyUniformlyOn (fun N s => ∑ n ∈ Finset.range N, tailTerm n s) T atTop
      {s : ℂ | 1 / 2 < s.re}) :
    TendstoLocallyUniformlyOn
      (fun N s => (∏ p ∈ N.primesBelow, (1 - ((p : ℕ) : ℂ) ^ (-s))) * Complex.exp (E N s))
      (fun s => Complex.exp (T s - D s)) atTop {s : ℂ | 1 / 2 < s.re} := by
  have hU : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA : TendstoLocallyUniformlyOn
      (fun N s => (∑ n ∈ Finset.range N, tailTerm n s) - (primeSum N s - E N s)) (fun s => T s - D s) atTop
      {s : ℂ | 1 / 2 < s.re} := hT.sub hD
  have hAc : ∀ N, ContinuousOn (fun s => (∑ n ∈ Finset.range N, tailTerm n s) - (primeSum N s - E N s))
      {s : ℂ | 1 / 2 < s.re} := fun N => (continuousOn_tail N).sub ((continuousOn_primeSum N).sub (hEc N))
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU] at hA ⊢
  intro K hKU hK
  have hK' := hA K hKU hK
  have hac : ContinuousOn (fun s => T s - D s) K :=
    hK'.continuousOn (Frequently.of_forall fun N => (hAc N).mono hKU)
  obtain ⟨R, hR⟩ := (hK.image_of_continuousOn hac).isBounded.exists_norm_le
  set B : Set ℂ := Metric.closedBall 0 (R + 1)
  have huc : UniformContinuousOn Complex.exp B :=
    (isCompact_closedBall 0 (R + 1)).uniformContinuousOn_of_continuous Complex.continuous_exp.continuousOn
  have hfB : ∀ x ∈ K, T x - D x ∈ B := fun x hx => by
    simp only [B, Metric.mem_closedBall, dist_zero_right]
    linarith [hR _ ⟨x, hx, rfl⟩]
  have hFB : ∀ᶠ N in atTop, ∀ x ∈ K,
      (∑ n ∈ Finset.range N, tailTerm n x) - (primeSum N x - E N x) ∈ B := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hK') 1 one_pos] with N hN x hx
    simp only [B, Metric.mem_closedBall, dist_zero_right]
    have h1 := hN x hx
    rw [dist_eq_norm] at h1
    have h2 := hR _ ⟨x, hx, rfl⟩
    have h3 := norm_sub_le (T x - D x) ((T x - D x) - ((∑ n ∈ Finset.range N, tailTerm n x) - (primeSum N x - E N x)))
    rw [sub_sub_cancel] at h3
    linarith
  have hexp := huc.comp_tendstoUniformlyOn_eventually hFB hfB hK'
  refine hexp.congr ?_
  filter_upwards with N x hx
  have hx' : 0 < x.re := by have : 1 / 2 < x.re := hKU hx; linarith
  exact (stage_eq_exp E N hx').symm

end RH.DeepRH

end
