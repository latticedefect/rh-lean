-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ArgumentPrinciple.lean @ 406163015 :: BrandtBridge.Bridge.ArgumentPrinciple.rectIntegral_inv_sub
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['integral_mul_inv_affine', 'log_neg_sub_log_of_im_neg', 'log_sub_log_neg_of_im_pos'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_ArgumentPrinciple_rectIntegral_inv_sub.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

-- ---- from ArgumentPrinciple.lean
open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval Real

namespace RH.ArgumentPrinciple

/-! ### Linearity and congruence of the boundary integral -/

/-! ### Item 1a: `∮ (s - ρ)⁻¹ = 2πi` around a rectangle containing `ρ` -/

/-- FTC for `log` along an affine path staying in the slit plane. -/
private lemma integral_mul_inv_affine (a b : ℝ) (α β : ℂ)
    (hp : ∀ t ∈ [[a, b]], α + t * β ∈ slitPlane) :
    ∫ t : ℝ in a..b, β * (α + t * β)⁻¹ = log (α + b * β) - log (α + a * β) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => α + t * β) β t := by
    intro t
    have := ((hasDerivAt_id t).ofReal_comp.mul_const β).const_add α
    simpa using this
  apply integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => log (α + t * β))
  · intro t ht
    have := (hd t).clog_real (hp t ht)
    simpa [div_eq_mul_inv] using this
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.inv₀ (by fun_prop)
    intro t ht; exact slitPlane_ne_zero (hp t ht)

private lemma log_sub_log_neg_of_im_pos {u : ℂ} (hu : 0 < u.im) : log u - log (-u) = π * I := by
  apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_sub_pi_of_im_pos hu]

private lemma log_neg_sub_log_of_im_neg {u : ℂ} (hu : u.im < 0) : log (-u) - log u = π * I := by
  apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_add_pi_of_im_neg hu]

theorem _root_.P2MW.S_RH_ArgumentPrinciple_rectIntegral_inv_sub.solution {z w ρ : ℂ} (hρ : ρ ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) :
    rectIntegral (fun s => (s - ρ)⁻¹) z w = 2 * π * I := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hρ
  simp only [rectIntegral]
  -- bottom edge: lower half plane
  have eB : ∫ x : ℝ in z.re..w.re, ((x : ℂ) + z.im * I - ρ)⁻¹ =
      log ((z.im * I - ρ) + w.re * 1) - log ((z.im * I - ρ) + z.re * 1) := by
    rw [← integral_mul_inv_affine]
    · congr 1; ext x; ring
    · intro t _; rw [mem_slitPlane_iff]; right; simp; linarith
  -- top edge: upper half plane
  have eT : ∫ x : ℝ in z.re..w.re, ((x : ℂ) + w.im * I - ρ)⁻¹ =
      log ((w.im * I - ρ) + w.re * 1) - log ((w.im * I - ρ) + z.re * 1) := by
    rw [← integral_mul_inv_affine]
    · congr 1; ext x; ring
    · intro t _; rw [mem_slitPlane_iff]; right; simp; linarith
  -- right edge: right half plane
  have eR : I • ∫ y : ℝ in z.im..w.im, ((re w : ℂ) + y * I - ρ)⁻¹ =
      log ((re w - ρ) + w.im * I) - log ((re w - ρ) + z.im * I) := by
    rw [← integral_mul_inv_affine, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    · congr 1; ext x; ring
    · intro t _; rw [mem_slitPlane_iff]; left; simp; linarith
  -- left edge: use the branch `log (ρ - s)`
  have eL : I • ∫ y : ℝ in z.im..w.im, ((re z : ℂ) + y * I - ρ)⁻¹ =
      log ((ρ - re z) + w.im * (-I)) - log ((ρ - re z) + z.im * (-I)) := by
    rw [← integral_mul_inv_affine, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    · congr 1; ext x
      rw [show (ρ - (re z : ℂ)) + x * (-I) = -((re z : ℂ) + x * I - ρ) by ring, inv_neg]
      ring
    · intro t _; rw [mem_slitPlane_iff]; left; simp; linarith
  rw [eB, eT, eR, eL]
  set P1 : ℂ := (z.im * I - ρ) + z.re * 1
  set P4 : ℂ := (w.im * I - ρ) + z.re * 1
  rw [show (re w - ρ) + w.im * I = (w.im * I - ρ) + w.re * 1 by ring,
    show (re w - ρ) + z.im * I = (z.im * I - ρ) + w.re * 1 by ring,
    show (ρ - re z) + w.im * (-I) = -P4 by simp only [P4]; ring,
    show (ρ - re z) + z.im * (-I) = -P1 by simp only [P1]; ring]
  have hP4 : 0 < P4.im := by simp [P4]; linarith
  have hP1 : P1.im < 0 := by simp [P1]; linarith
  have k4 := log_sub_log_neg_of_im_pos hP4
  have k1 := log_neg_sub_log_of_im_neg hP1
  linear_combination k4 + k1

/-! ### Item 1: one simple pole -/

/-! ### Item 4: the argument principle, given a factorisation -/

/-! ### Item 2: finitely many zeros in a compact set -/

/-! ### Item 3: global factorisation of a finite zero set -/

/-! ### Item 5: the argument principle for an entire function -/

end RH.ArgumentPrinciple
