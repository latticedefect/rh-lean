-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ArgumentPrinciple.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.ArgumentPrinciple.finite_zeros_of_isCompact as RH.ArgumentPrinciple.finite_zeros_of_isCompact (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_ArgumentPrinciple_finite_zeros_of_isCompact
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Connected.Basic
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

/-- **Item 2.** An analytic function on a preconnected set `U`, not identically zero there, has
only finitely many zeros in any compact `K ⊆ U`. -/
@[blueprint "thm:argumentprinciple-finite-zeros-of-iscompact"]
theorem finite_zeros_of_isCompact {U K : Set ℂ} {f : ℂ → ℂ} (hUc : IsPreconnected U)
    (hKU : K ⊆ U) (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f U) (hne : ∃ s ∈ U, f s ≠ 0) :
    {s ∈ K | f s = 0}.Finite := by p2m_exact_reverting @P2MW.S_RH_ArgumentPrinciple_finite_zeros_of_isCompact.solution

/-! ### Item 3: global factorisation of a finite zero set -/

/-! ### Item 5: the argument principle for an entire function -/

end RH.ArgumentPrinciple
