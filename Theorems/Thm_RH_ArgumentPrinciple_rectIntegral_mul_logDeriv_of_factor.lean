-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ArgumentPrinciple.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.ArgumentPrinciple.rectIntegral_mul_logDeriv_of_factor as RH.ArgumentPrinciple.rectIntegral_mul_logDeriv_of_factor (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_ArgumentPrinciple_rectIntegral_mul_logDeriv_of_factor
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Logic.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval Real

namespace RH.ArgumentPrinciple

/-! ### Linearity and congruence of the boundary integral -/

/-! ### Item 1a: `∮ (s - ρ)⁻¹ = 2πi` around a rectangle containing `ρ` -/

/-! ### Item 1: one simple pole -/

/-! ### Item 4: the argument principle, given a factorisation -/

open scoped Classical in
/-- **Item 4 (argument principle, factorised form).** Let `z` be the lower-left corner of the
rectangle. Suppose that near every boundary point `f = (∏_{i ∈ S} (s - ρᵢ)^{mᵢ}) · g`, with `g`
analytic and zero-free on the closed rectangle, no `ρᵢ` on the boundary, and `h` complex
differentiable on the closed rectangle. Then
`∮_{∂R} h · f'/f = 2πi · Σ_{ρᵢ ∈ R°} mᵢ · h(ρᵢ)`. -/
@[blueprint "thm:argumentprinciple-rectintegral-mul-logderiv-of-factor"]
theorem rectIntegral_mul_logDeriv_of_factor {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    {ι : Type*} (S : Finset ι) (ρ : ι → ℂ) (m : ι → ℕ) {f g h : ℂ → ℂ}
    (hρ : ∀ i ∈ S, ρ i ∉ bdry z w)
    (hfac : ∀ x ∈ bdry z w, f =ᶠ[𝓝 x] fun s => (∏ i ∈ S, (s - ρ i) ^ m i) * g s)
    (hg : ∀ x ∈ rect z w, AnalyticAt ℂ g x) (hg0 : ∀ x ∈ rect z w, g x ≠ 0)
    (hh : ∀ x ∈ rect z w, DifferentiableAt ℂ h x) :
    rectIntegral (fun s => h s * logDeriv f s) z w =
      2 * π * I * ∑ i ∈ S with ρ i ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im, (m i : ℂ) * h (ρ i) := by p2m_exact_reverting @P2MW.S_RH_ArgumentPrinciple_rectIntegral_mul_logDeriv_of_factor.solution

/-! ### Item 2: finitely many zeros in a compact set -/

/-! ### Item 3: global factorisation of a finite zero set -/

/-! ### Item 5: the argument principle for an entire function -/

end RH.ArgumentPrinciple
