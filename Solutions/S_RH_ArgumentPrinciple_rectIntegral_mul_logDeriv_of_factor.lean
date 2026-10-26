-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ArgumentPrinciple.lean @ 406163015 :: BrandtBridge.Bridge.ArgumentPrinciple.rectIntegral_mul_logDeriv_of_factor
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['logDeriv_sub_const_pow', 'rectIntegral_eq_zero_of_differentiableAt', 'rectIntegral_mul_inv_sub_of_not_mem', 'rectIntegral_sum', 'rectIntegral_zero'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_ArgumentPrinciple_rectIntegral_mul_logDeriv_of_factor.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_ArgumentPrinciple_openRect_eq', 'RH_ArgumentPrinciple_rectIntegral_add', 'RH_ArgumentPrinciple_rectIntegral_congr', 'RH_ArgumentPrinciple_rectIntegral_const_mul', 'RH_ArgumentPrinciple_rectIntegral_mul_inv_sub'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Theorems.Thm_RH_ArgumentPrinciple_openRect_eq
import Theorems.Thm_RH_ArgumentPrinciple_rectIntegral_add
import Theorems.Thm_RH_ArgumentPrinciple_rectIntegral_congr
import Theorems.Thm_RH_ArgumentPrinciple_rectIntegral_const_mul
import Theorems.Thm_RH_ArgumentPrinciple_rectIntegral_mul_inv_sub
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Logic.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.UniformSpace.Defs

-- ---- from ArgumentPrinciple.lean
open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval Real

namespace RH.ArgumentPrinciple

/-! ### Linearity and congruence of the boundary integral -/

section linear

variable {z w : ℂ}

private lemma rectIntegral_zero : rectIntegral (fun _ => 0) z w = 0 := by
  simp [rectIntegral]

private lemma rectIntegral_sum {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i ∈ S, ContinuousOn (F i) (bdry z w)) :
    rectIntegral (fun s => ∑ i ∈ S, F i s) z w = ∑ i ∈ S, rectIntegral (F i) z w := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using rectIntegral_zero
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    rw [rectIntegral_add (hF a (Finset.mem_insert_self a S)), ih fun i hi =>
      hF i (Finset.mem_insert_of_mem hi)]
    exact continuousOn_finsetSum _ fun i hi => hF i (Finset.mem_insert_of_mem hi)

/-- Cauchy–Goursat in the pointwise form used below. -/
private lemma rectIntegral_eq_zero_of_differentiableAt {f : ℂ → ℂ}
    (hf : ∀ x ∈ rect z w, DifferentiableAt ℂ f x) : rectIntegral f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    fun x hx => (hf x hx).differentiableWithinAt

end linear

/-! ### Item 1a: `∮ (s - ρ)⁻¹ = 2πi` around a rectangle containing `ρ` -/

/-! ### Item 1: one simple pole -/

/-- **Item 1, outside case.** A pole outside the closed rectangle contributes nothing. -/
private theorem rectIntegral_mul_inv_sub_of_not_mem {z w ρ : ℂ} {h : ℂ → ℂ} (hρ : ρ ∉ rect z w)
    (hh : ∀ x ∈ rect z w, DifferentiableAt ℂ h x) :
    rectIntegral (fun s => h s * (s - ρ)⁻¹) z w = 0 :=
  rectIntegral_eq_zero_of_differentiableAt fun x hx =>
    (hh x hx).mul ((differentiableAt_id.sub_const ρ).inv
      (sub_ne_zero.2 (ne_of_mem_of_not_mem hx hρ)))

/-! ### Item 4: the argument principle, given a factorisation -/

private lemma logDeriv_sub_const_pow (c s : ℂ) (n : ℕ) :
    logDeriv (fun x => (x - c) ^ n) s = n * (s - c)⁻¹ := by
  rw [logDeriv_fun_pow (by fun_prop) n]
  simp [logDeriv_apply]

open scoped Classical in
/-- **Item 4 (argument principle, factorised form).** Let `z` be the lower-left corner of the
rectangle. Suppose that near every boundary point `f = (∏_{i ∈ S} (s - ρᵢ)^{mᵢ}) · g`, with `g`
analytic and zero-free on the closed rectangle, no `ρᵢ` on the boundary, and `h` complex
differentiable on the closed rectangle. Then
`∮_{∂R} h · f'/f = 2πi · Σ_{ρᵢ ∈ R°} mᵢ · h(ρᵢ)`. -/
theorem _root_.P2MW.S_RH_ArgumentPrinciple_rectIntegral_mul_logDeriv_of_factor.solution {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    {ι : Type*} (S : Finset ι) (ρ : ι → ℂ) (m : ι → ℕ) {f g h : ℂ → ℂ}
    (hρ : ∀ i ∈ S, ρ i ∉ bdry z w)
    (hfac : ∀ x ∈ bdry z w, f =ᶠ[𝓝 x] fun s => (∏ i ∈ S, (s - ρ i) ^ m i) * g s)
    (hg : ∀ x ∈ rect z w, AnalyticAt ℂ g x) (hg0 : ∀ x ∈ rect z w, g x ≠ 0)
    (hh : ∀ x ∈ rect z w, DifferentiableAt ℂ h x) :
    rectIntegral (fun s => h s * logDeriv f s) z w =
      2 * π * I * ∑ i ∈ S with ρ i ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im, (m i : ℂ) * h (ρ i) := by
  classical
  have hne : ∀ s ∈ bdry z w, ∀ i ∈ S, s - ρ i ≠ 0 := fun s hs i hi =>
    sub_ne_zero.2 fun e => hρ i hi (e ▸ hs)
  -- `h · logDeriv g` is differentiable on the closed rectangle
  have hlg : ∀ x ∈ rect z w, DifferentiableAt ℂ (fun s => h s * logDeriv g s) x := by
    intro x hx
    have : logDeriv g = fun s => deriv g s / g s := rfl
    rw [this]
    exact (hh x hx).mul ((hg x hx).deriv.differentiableAt.div (hg x hx).differentiableAt
      (hg0 x hx))
  -- pointwise decomposition on the boundary
  have heq : EqOn (fun s => h s * logDeriv f s)
      (fun s => (∑ i ∈ S, (m i : ℂ) * (h s * (s - ρ i)⁻¹)) + h s * logDeriv g s) (bdry z w) := by
    intro s hs
    have hsR : s ∈ rect z w := hs.1
    simp only
    rw [(logDeriv_congr_nhds (hfac s hs)).eq_of_nhds]
    rw [logDeriv_mul s (Finset.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (hne s hs i hi))
      (hg0 s hsR) (by fun_prop) (hg s hsR).differentiableAt]
    rw [logDeriv_prod (f := fun i s => (s - ρ i) ^ m i)
      (fun i hi => pow_ne_zero _ (hne s hs i hi)) (fun i _ => by fun_prop)]
    simp only [logDeriv_sub_const_pow, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  have hc1 : ∀ i ∈ S, ContinuousOn (fun s => (m i : ℂ) * (h s * (s - ρ i)⁻¹)) (bdry z w) :=
    fun i hi s hs => (continuousAt_const.mul ((hh s hs.1).continuousAt.mul
      ((continuousAt_id.sub continuousAt_const).inv₀ (hne s hs i hi)))).continuousWithinAt
  have hc2 : ContinuousOn (fun s => h s * logDeriv g s) (bdry z w) :=
    fun s hs => (hlg s hs.1).continuousAt.continuousWithinAt
  rw [rectIntegral_congr heq, rectIntegral_add (f := fun s => ∑ i ∈ S, (m i : ℂ) *
      (h s * (s - ρ i)⁻¹)) (continuousOn_finsetSum _ hc1) hc2,
    rectIntegral_sum S _ hc1, rectIntegral_eq_zero_of_differentiableAt hlg, add_zero,
    Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [rectIntegral_const_mul]
  split_ifs with hin
  · rw [rectIntegral_mul_inv_sub hin hh]; ring
  · have hout : ρ i ∉ rect z w := by
      intro hR
      apply hρ i hi
      refine ⟨hR, ?_⟩
      rwa [openRect_eq hre him]
    rw [rectIntegral_mul_inv_sub_of_not_mem hout hh]; ring

/-! ### Item 2: finitely many zeros in a compact set -/

/-! ### Item 3: global factorisation of a finite zero set -/

/-! ### Item 5: the argument principle for an entire function -/

end RH.ArgumentPrinciple
