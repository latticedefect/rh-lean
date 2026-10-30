-- GENERATED from dag/plans/2026-10-29_closing_shot.md@99066a1 §12 :: RH.Shot.xi_zero_one_sub_conj
-- (intake copy intake/raw/plans_2026-10-29/closing_shot/S12_LemmaR.lean: the plan's code block verbatim; compiled at the pin as module Plans.ClosingShot.S12_LemmaR = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Shot_xi_zero_one_sub_conj.solution`;
-- 4 inline helper(s) kept `private` in their source namespaces: ["xi_differentiable'", 'xi_one_sub', 'Gammaℝ_conj', 'xi_conj'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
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

open Complex RH.ArgumentPrinciple

namespace RH.Shot

private lemma xi_differentiable' : Differentiable ℂ xi := by
  unfold xi
  exact ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add_const 1

private lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

private lemma Gammaℝ_conj (s : ℂ) : Gammaℝ (starRingEnd ℂ s) = starRingEnd ℂ (Gammaℝ s) := by
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, ← Complex.Gamma_conj]
  congr 1
  · rw [show -starRingEnd ℂ s / 2 = starRingEnd ℂ (-s / 2) by rw [map_div₀, map_neg, map_ofNat]]
    rw [Complex.cpow_conj _ _ (by rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_pos.ne)]
    simp
  · congr 1; rw [map_div₀, map_ofNat]

private lemma xi_conj (s : ℂ) : xi (starRingEnd ℂ s) = starRingEnd ℂ (xi s) := by
  have hg : AnalyticOnNhd ℂ (fun z => starRingEnd ℂ (xi (starRingEnd ℂ z))) Set.univ :=
    DifferentiableOn.analyticOnNhd (fun z _ =>
      (differentiableAt_conj_conj_iff.mpr (xi_differentiable' _)).differentiableWithinAt) isOpen_univ
  have hx : AnalyticOnNhd ℂ xi Set.univ := xi_differentiable'.differentiableOn.analyticOnNhd isOpen_univ
  have key : ∀ z : ℂ, 1 < z.re → starRingEnd ℂ (xi (starRingEnd ℂ z)) = xi z := by
    intro z hz
    have hz0 : z ≠ 0 := fun h => by rw [h] at hz; norm_num at hz
    have hz1 : z ≠ 1 := fun h => by rw [h] at hz; norm_num at hz
    have hcz : 1 < (starRingEnd ℂ z).re := by simpa using hz
    have hc0 : starRingEnd ℂ z ≠ 0 := fun h => by rw [h] at hcz; norm_num at hcz
    have hc1 : starRingEnd ℂ z ≠ 1 := fun h => by rw [h] at hcz; norm_num at hcz
    have hxi : ∀ u : ℂ, u ≠ 0 → u ≠ 1 → 0 < u.re →
        xi u = u * (u - 1) * (Gammaℝ u * riemannZeta u) := by
      intro u h0 h1 hpos
      have hΓ := Complex.Gammaℝ_ne_zero_of_re_pos hpos
      rw [riemannZeta_def_of_ne_zero h0, mul_div_cancel₀ _ hΓ]
      unfold xi
      rw [completedRiemannZeta_eq]
      field_simp [sub_ne_zero.mpr h1, sub_ne_zero.mpr (Ne.symm h1)]
      ring
    rw [hxi _ hc0 hc1 (by linarith), hxi _ hz0 hz1 (by linarith), Gammaℝ_conj, riemannZeta_conj]
    simp [map_mul, map_sub]
  have hEq := hg.eqOn_of_preconnected_of_eventuallyEq hx isPreconnected_univ (Set.mem_univ (2 : ℂ)) (by
    have hW : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hW.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    exact key z hz)
  have := hEq (Set.mem_univ (starRingEnd ℂ s))
  simp only [Complex.conj_conj] at this
  rw [← this]

theorem _root_.P2MW.S_RH_Shot_xi_zero_one_sub_conj.solution {ρ : ℂ} (h : xi ρ = 0) : xi (1 - starRingEnd ℂ ρ) = 0 := by
  rw [xi_one_sub, xi_conj, h, map_zero]

end RH.Shot

end
