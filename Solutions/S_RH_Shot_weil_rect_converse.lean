-- GENERATED from dag/plans/2026-10-29_closing_shot.md@99066a1 §12 :: RH.Shot.weil_rect_converse
-- (intake copy intake/raw/plans_2026-10-29/closing_shot/S12_LemmaR.lean: the plan's code block verbatim; compiled at the pin as module Plans.ClosingShot.S12_LemmaR = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Shot_weil_rect_converse.solution`;
-- 3 inline helper(s) kept `private` in their source namespaces: ["xi_differentiable'", "xi_zero'", "testH_apply'"];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Definitions.Def_RH_Shot_TestH
import Definitions.Def_RH_Shot_Xi
import Theorems.Thm_RH_ArgumentPrinciple_finite_zeros_rect
import Theorems.Thm_RH_ArgumentPrinciple_two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.NumberTheory.LSeries.RiemannZeta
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
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

section

open Complex RH.ArgumentPrinciple

namespace RH.Shot

private lemma xi_differentiable' : Differentiable ℂ xi := by
  unfold xi
  exact ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add_const 1

private lemma xi_zero' : xi 0 = 1 := by simp [xi]

private lemma testH_apply' (p : Polynomial ℂ) (s : ℂ) :
    testH p s = p.eval s * starRingEnd ℂ (p.eval (1 - starRingEnd ℂ s)) := by
  unfold testH
  congr 1
  rw [Polynomial.eval_map, show (1 - s) = starRingEnd ℂ (1 - starRingEnd ℂ s) by simp,
    Polynomial.eval₂_at_apply]

theorem _root_.P2MW.S_RH_Shot_weil_rect_converse.solution {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hbd : ∀ s ∈ bdry z w, xi s ≠ 0)
    (hline : ∀ ρ ∈ rect z w, xi ρ = 0 → ρ.re = 1 / 2) (p : Polynomial ℂ) :
    0 ≤ ((2 * (Real.pi : ℂ) * I)⁻¹ * rectIntegral (fun s => testH p s * logDeriv xi s) z w).re := by
  have hne : ∃ s, xi s ≠ 0 := ⟨0, by rw [xi_zero']; exact one_ne_zero⟩
  rw [two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire xi_differentiable' hne hre him hbd
    (fun x _ => by unfold testH; fun_prop)]
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun ρ hρ => ?_
  have hρ' : ρ ∈ rect z w ∧ xi ρ = 0 := by simpa using hρ
  have hfix : 1 - starRingEnd ℂ ρ = ρ := by
    apply Complex.ext
    · simp [hline ρ hρ'.1 hρ'.2]; norm_num
    · simp
  rw [testH_apply', hfix, Complex.mul_conj]
  have : ((analyticOrderNatAt xi ρ : ℂ) * (Complex.normSq (Polynomial.eval ρ p) : ℂ)).re
      = (analyticOrderNatAt xi ρ : ℝ) * Complex.normSq (Polynomial.eval ρ p) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [this]
  exact mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)

end RH.Shot

end
