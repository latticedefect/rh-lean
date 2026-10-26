-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ArgumentPrinciple.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.ArgumentPrinciple.rectIntegral_mul_logDeriv_entire as RH.ArgumentPrinciple.rectIntegral_mul_logDeriv_entire (proof cut at `:=`, `by sorry`). Its statement cites the node theorem(s) RH_ArgumentPrinciple_finite_zeros_rect: their stubs are imported.
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_ArgumentPrinciple_rectIntegral_mul_logDeriv_entire
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Theorems.Thm_RH_ArgumentPrinciple_finite_zeros_rect
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Filter.Basic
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

/-! ### Item 2: finitely many zeros in a compact set -/

/-! ### Item 3: global factorisation of a finite zero set -/

/-! ### Item 5: the argument principle for an entire function -/

/-- **Item 5 (argument principle for an entire function).** Let `f` be entire and not identically
zero, `h` complex differentiable on the closed rectangle with lower-left corner `z` and
upper-right corner `w`, and `f ≠ 0` on the boundary. Then
`∮_{∂R} h · f'/f = 2πi · Σ_{ρ ∈ R, f ρ = 0} ord_ρ(f) · h(ρ)`
(all these zeros lie in the open rectangle). -/
@[blueprint "thm:argumentprinciple-rectintegral-mul-logderiv-entire"]
theorem rectIntegral_mul_logDeriv_entire {f h : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : ∃ s, f s ≠ 0) {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hbd : ∀ s ∈ bdry z w, f s ≠ 0) (hh : ∀ x ∈ rect z w, DifferentiableAt ℂ h x) :
    rectIntegral (fun s => h s * logDeriv f s) z w =
      2 * π * I * ∑ ρ ∈ (finite_zeros_rect hf hf0 z w).toFinset,
        (analyticOrderNatAt f ρ : ℂ) * h ρ := by p2m_exact_reverting @P2MW.S_RH_ArgumentPrinciple_rectIntegral_mul_logDeriv_entire.solution

end RH.ArgumentPrinciple
