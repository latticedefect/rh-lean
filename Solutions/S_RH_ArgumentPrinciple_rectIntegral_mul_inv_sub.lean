-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ArgumentPrinciple.lean @ 406163015 :: BrandtBridge.Bridge.ArgumentPrinciple.rectIntegral_mul_inv_sub
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['mem_openRect_of_mem', 'not_mem_bdry_of_mem_openRect'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_ArgumentPrinciple_rectIntegral_mul_inv_sub.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_ArgumentPrinciple_openRect_subset_rect', 'RH_ArgumentPrinciple_rectIntegral_add', 'RH_ArgumentPrinciple_rectIntegral_congr', 'RH_ArgumentPrinciple_rectIntegral_const_mul', 'RH_ArgumentPrinciple_rectIntegral_inv_sub'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Theorems.Thm_RH_ArgumentPrinciple_openRect_subset_rect
import Theorems.Thm_RH_ArgumentPrinciple_rectIntegral_add
import Theorems.Thm_RH_ArgumentPrinciple_rectIntegral_congr
import Theorems.Thm_RH_ArgumentPrinciple_rectIntegral_const_mul
import Theorems.Thm_RH_ArgumentPrinciple_rectIntegral_inv_sub
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Torsor.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Defs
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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

-- ---- from ArgumentPrinciple.lean
open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval Real

namespace RH.ArgumentPrinciple

/-! ### Linearity and congruence of the boundary integral -/

/-! ### Item 1a: `∮ (s - ρ)⁻¹ = 2πi` around a rectangle containing `ρ` -/

/-! ### Item 1: one simple pole -/

private lemma mem_openRect_of_mem {z w ρ : ℂ} (hρ : ρ ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) :
    ρ ∈ openRect z w := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hρ
  refine ⟨?_, ?_⟩
  · rw [mem_preimage, mem_Ioo, min_eq_left (by linarith), max_eq_right (by linarith)]; exact ⟨h1, h2⟩
  · rw [mem_preimage, mem_Ioo, min_eq_left (by linarith), max_eq_right (by linarith)]; exact ⟨h3, h4⟩

private lemma not_mem_bdry_of_mem_openRect {z w ρ : ℂ} (hρ : ρ ∈ openRect z w) : ρ ∉ bdry z w :=
  fun hb => hb.2 hρ

/-- **Item 1 (one simple pole).** For `h` complex differentiable at every point of the closed
rectangle and `ρ` in the open rectangle (with `z` the lower-left corner),
`∮_{∂R} h(s)/(s - ρ) ds = 2πi · h(ρ)`. -/
theorem _root_.P2MW.S_RH_ArgumentPrinciple_rectIntegral_mul_inv_sub.solution {z w ρ : ℂ} {h : ℂ → ℂ}
    (hρ : ρ ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im)
    (hh : ∀ x ∈ rect z w, DifferentiableAt ℂ h x) :
    rectIntegral (fun s => h s * (s - ρ)⁻¹) z w = 2 * π * I * h ρ := by
  have hρb : ρ ∉ bdry z w := not_mem_bdry_of_mem_openRect (mem_openRect_of_mem hρ)
  have hcont : ContinuousOn (dslope h ρ) (rect z w) := fun x hx => by
    rcases eq_or_ne x ρ with rfl | hne
    · exact (continuousAt_dslope_same.2 (hh _ hx)).continuousWithinAt
    · exact ((differentiableAt_dslope_of_ne hne).2 (hh x hx)).continuousAt.continuousWithinAt
  have h0 : rectIntegral (dslope h ρ) z w = 0 :=
    integral_boundary_rect_eq_zero_of_differentiable_on_off_countable _ z w {ρ}
      (countable_singleton ρ) hcont
      (fun x hx => (differentiableAt_dslope_of_ne hx.2).2 (hh x (openRect_subset_rect z w hx.1)))
  have hinv : ContinuousOn (fun s => (s - ρ)⁻¹) (bdry z w) :=
    ContinuousOn.inv₀ (by fun_prop) fun s hs => sub_ne_zero.2 (fun e => hρb (e ▸ hs))
  have heq : EqOn (fun s => h s * (s - ρ)⁻¹) (fun s => dslope h ρ s + h ρ * (s - ρ)⁻¹)
      (bdry z w) := by
    intro s hs
    have hne : s ≠ ρ := fun e => hρb (e ▸ hs)
    have hne' : s - ρ ≠ 0 := sub_ne_zero.2 hne
    simp only [dslope_of_ne _ hne, slope_def_field]
    field_simp
    ring
  rw [rectIntegral_congr heq, rectIntegral_add (f := dslope h ρ) (g := fun s => h ρ * (s - ρ)⁻¹)
    (hcont.mono sdiff_subset) (continuousOn_const.mul hinv),
    rectIntegral_const_mul, h0, rectIntegral_inv_sub hρ]
  ring

/-! ### Item 4: the argument principle, given a factorisation -/

/-! ### Item 2: finitely many zeros in a compact set -/

/-! ### Item 3: global factorisation of a finite zero set -/

/-! ### Item 5: the argument principle for an entire function -/

end RH.ArgumentPrinciple
