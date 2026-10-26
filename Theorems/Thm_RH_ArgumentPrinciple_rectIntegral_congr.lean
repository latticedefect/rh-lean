-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ArgumentPrinciple.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.ArgumentPrinciple.rectIntegral_congr as RH.ArgumentPrinciple.rectIntegral_congr (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_ArgumentPrinciple_rectIntegral_congr
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval Real

namespace RH.ArgumentPrinciple

/-! ### Linearity and congruence of the boundary integral -/

section linear

variable {z w : ℂ}

/-- The boundary integral only sees the values on the boundary. -/
@[blueprint "thm:argumentprinciple-rectintegral-congr"]
lemma rectIntegral_congr {f g : ℂ → ℂ} (h : EqOn f g (bdry z w)) :
    rectIntegral f z w = rectIntegral g z w := by p2m_exact_reverting @P2MW.S_RH_ArgumentPrinciple_rectIntegral_congr.solution

end linear

/-! ### Item 1a: `∮ (s - ρ)⁻¹ = 2πi` around a rectangle containing `ρ` -/

/-! ### Item 1: one simple pole -/

/-! ### Item 4: the argument principle, given a factorisation -/

/-! ### Item 2: finitely many zeros in a compact set -/

/-! ### Item 3: global factorisation of a finite zero set -/

/-! ### Item 5: the argument principle for an entire function -/

end RH.ArgumentPrinciple
