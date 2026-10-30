-- GENERATED from dag/plans/2026-10-29_closing_shot.md@99066a1 §13 C_iff.lean :: RH.ShotScratch.hsym_of_symm
-- (intake copy intake/raw/plans_2026-10-29/closing_shot/S13_C_iff.lean: the plan's code block verbatim; compiled at the pin as module Plans.ClosingShot.S13_C_iff = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Shot_hsym_of_symm.solution`;
-- 6 inline helper(s) kept `private` in their source namespaces: ['xi_differentiable', 'xi_one_sub', 'Gammaℝ_conj', 'xi_eq_of_re_pos', 'xi_conj', 'xi_one_sub_conj'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Definitions.Def_RH_Shot_Xi
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.Contractible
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
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Order.Lattice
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
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs

section

open Complex RH.ArgumentPrinciple ComplexConjugate

namespace RH.Shot
open RH.Shot

private lemma xi_differentiable : Differentiable ℂ xi := by
  unfold xi
  exact ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add_const 1

private lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi; rw [completedRiemannZeta₀_one_sub]; ring

private lemma Gammaℝ_conj (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, ← Gamma_conj]
  congr 1
  · rw [show -(conj s) / 2 = conj (-s / 2) by simp [map_div₀, map_ofNat]]
    rw [cpow_conj _ _ (by rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_pos.ne)]
    simp
  · simp [map_div₀, map_ofNat]

private lemma xi_eq_of_re_pos (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xi s = s * (s - 1) * completedRiemannZeta s := by
  unfold xi
  rw [completedRiemannZeta_eq]
  field_simp [sub_ne_zero.mpr h1, sub_ne_zero.mpr (Ne.symm h1)]
  ring

private lemma xi_conj (s : ℂ) : xi (conj s) = conj (xi s) := by
  have hg_an : AnalyticOnNhd ℂ (fun z ↦ conj (xi (conj z))) Set.univ :=
    DifferentiableOn.analyticOnNhd
      (fun z _ ↦ (differentiableAt_conj_conj_iff.mpr (xi_differentiable _)).differentiableWithinAt)
      isOpen_univ
  have hxi_an : AnalyticOnNhd ℂ xi Set.univ :=
    xi_differentiable.differentiableOn.analyticOnNhd isOpen_univ
  have hgz (z : ℂ) (hz : 1 < z.re) : conj (xi (conj z)) = xi z := by
    have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz; linarith
    have hz1 : z ≠ 1 := fun h => by rw [h] at hz; simp at hz
    have hcz0 : conj z ≠ 0 := by simpa using hz0
    have hcz1 : conj z ≠ 1 := fun h => hz1 (by simpa using congrArg conj h)
    have hzre : 0 < z.re := by linarith
    have hczre : 0 < (conj z).re := by simpa using hzre
    rw [xi_eq_of_re_pos _ hcz0 hcz1, xi_eq_of_re_pos _ hz0 hz1]
    have hΛ : ∀ u : ℂ, 0 < u.re → completedRiemannZeta u = Gammaℝ u * riemannZeta u := by
      intro u hu
      have hu0 : u ≠ 0 := fun h => by rw [h] at hu; simp at hu
      rw [riemannZeta_def_of_ne_zero hu0, mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hu)]
    rw [hΛ _ hczre, hΛ _ hzre, Gammaℝ_conj, riemannZeta_conj]
    simp [map_mul, map_sub, map_one]
  have heq : Set.EqOn (fun z ↦ conj (xi (conj z))) xi Set.univ :=
    hg_an.eqOn_of_preconnected_of_eventuallyEq hxi_an isPreconnected_univ
      (Set.mem_univ (2 : ℂ))
      (Filter.eventuallyEq_of_mem
        ((isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)) hgz)
  simpa using congrArg conj (heq (Set.mem_univ s))

/-- The zero symmetry `ρ ↦ 1 − conj ρ` of ξ. -/
private lemma xi_one_sub_conj (s : ℂ) : xi (1 - conj s) = conj (xi s) := by
  rw [show 1 - conj s = conj (1 - s) by simp, xi_conj, xi_one_sub]

/-- `hsym` of `weil_rect` holds for any rectangle symmetric about `Re s = 1/2`. -/
lemma _root_.P2MW.S_RH_Shot_hsym_of_symm.solution {z w : ℂ} (hzw : z.re + w.re = 1) :
    ∀ ρ ∈ rect z w, xi ρ = 0 → (1 - starRingEnd ℂ ρ) ∈ rect z w ∧ xi (1 - starRingEnd ℂ ρ) = 0 := by
  intro ρ hρ hz
  refine ⟨?_, by rw [xi_one_sub_conj, hz, map_zero]⟩
  simp only [rect, Complex.mem_reProdIm] at hρ ⊢
  obtain ⟨h1, h2⟩ := hρ
  refine ⟨?_, by simpa using h2⟩
  simp only [sub_re, one_re, conj_re]
  rw [Set.mem_uIcc] at h1 ⊢
  rcases h1 with ⟨a, b⟩ | ⟨a, b⟩
  · left; constructor <;> linarith
  · right; constructor <;> linarith

end RH.Shot

end
