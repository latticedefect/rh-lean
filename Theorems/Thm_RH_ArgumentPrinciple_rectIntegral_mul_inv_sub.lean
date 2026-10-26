-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ArgumentPrinciple.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.ArgumentPrinciple.rectIntegral_mul_inv_sub as RH.ArgumentPrinciple.rectIntegral_mul_inv_sub (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_ArgumentPrinciple_rectIntegral_mul_inv_sub
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.Basic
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

/-- **Item 1 (one simple pole).** For `h` complex differentiable at every point of the closed
rectangle and `ρ` in the open rectangle (with `z` the lower-left corner),
`∮_{∂R} h(s)/(s - ρ) ds = 2πi · h(ρ)`. -/
@[blueprint "thm:argumentprinciple-rectintegral-mul-inv-sub"]
theorem rectIntegral_mul_inv_sub {z w ρ : ℂ} {h : ℂ → ℂ}
    (hρ : ρ ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im)
    (hh : ∀ x ∈ rect z w, DifferentiableAt ℂ h x) :
    rectIntegral (fun s => h s * (s - ρ)⁻¹) z w = 2 * π * I * h ρ := by p2m_exact_reverting @P2MW.S_RH_ArgumentPrinciple_rectIntegral_mul_inv_sub.solution

/-! ### Item 4: the argument principle, given a factorisation -/

/-! ### Item 2: finitely many zeros in a compact set -/

/-! ### Item 3: global factorisation of a finite zero set -/

/-! ### Item 5: the argument principle for an entire function -/

end RH.ArgumentPrinciple
