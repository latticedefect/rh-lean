-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ArgumentPrinciple.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.ArgumentPrinciple.right_mem_bdry as RH.ArgumentPrinciple.right_mem_bdry (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_ArgumentPrinciple_right_mem_bdry
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Topology.Defs.Filter

open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval Real

namespace RH.ArgumentPrinciple

@[blueprint "thm:argumentprinciple-right-mem-bdry"]
lemma right_mem_bdry {z w : ℂ} {y : ℝ} (hy : y ∈ [[z.im, w.im]]) : (re w + y * I : ℂ) ∈ bdry z w := by p2m_exact_reverting @P2MW.S_RH_ArgumentPrinciple_right_mem_bdry.solution

/-! ### Linearity and congruence of the boundary integral -/

/-! ### Item 1a: `∮ (s - ρ)⁻¹ = 2πi` around a rectangle containing `ρ` -/

/-! ### Item 1: one simple pole -/

/-! ### Item 4: the argument principle, given a factorisation -/

/-! ### Item 2: finitely many zeros in a compact set -/

/-! ### Item 3: global factorisation of a finite zero set -/

/-! ### Item 5: the argument principle for an entire function -/

end RH.ArgumentPrinciple
