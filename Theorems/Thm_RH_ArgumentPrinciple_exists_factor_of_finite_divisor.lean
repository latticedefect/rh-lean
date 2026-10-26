-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ArgumentPrinciple.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.ArgumentPrinciple.exists_factor_of_finite_divisor as RH.ArgumentPrinciple.exists_factor_of_finite_divisor (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_ArgumentPrinciple_exists_factor_of_finite_divisor
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Notation
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.LocallyFinsupp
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

/-- **Item 3.** Let `f` be analytic on an open set `V`, of finite order at every point of `V`, with
finitely many zeros in `V` (finite divisor support). Then `f = (∏_{u ∈ Z} (s - u)^{ord_u f}) · g`
near every point of `V`, where `Z` is the (finite) support of the divisor, i.e. the zero set of
`f` in `V`, and `g` is analytic and zero-free on `V`. Built on Mathlib's
`MeromorphicOn.extract_zeros_poles`. -/
@[blueprint "thm:argumentprinciple-exists-factor-of-finite-divisor"]
theorem exists_factor_of_finite_divisor {V : Set ℂ} {f : ℂ → ℂ} (hV : IsOpen V)
    (hf : AnalyticOnNhd ℂ f V) (hord : ∀ u ∈ V, analyticOrderAt f u ≠ ⊤)
    (hfin : (MeromorphicOn.divisor f V).support.Finite) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g V ∧ (∀ u ∈ V, g u ≠ 0) ∧
      ∀ x ∈ V, f =ᶠ[𝓝 x]
        fun s => (∏ u ∈ hfin.toFinset, (s - u) ^ analyticOrderNatAt f u) * g s := by p2m_exact_reverting @P2MW.S_RH_ArgumentPrinciple_exists_factor_of_finite_divisor.solution

/-! ### Item 5: the argument principle for an entire function -/

end RH.ArgumentPrinciple
