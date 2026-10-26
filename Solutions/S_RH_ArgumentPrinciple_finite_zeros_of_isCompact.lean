-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ArgumentPrinciple.lean @ 406163015 :: BrandtBridge.Bridge.ArgumentPrinciple.finite_zeros_of_isCompact
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_ArgumentPrinciple_finite_zeros_of_isCompact.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_ArgumentPrinciple_divisor_ne_zero_of_zero'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Theorems.Thm_RH_ArgumentPrinciple_divisor_ne_zero_of_zero
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Support
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Finite.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.LocallyFinsupp
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

-- ---- from ArgumentPrinciple.lean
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
theorem _root_.P2MW.S_RH_ArgumentPrinciple_finite_zeros_of_isCompact.solution {U K : Set ℂ} {f : ℂ → ℂ} (hUc : IsPreconnected U)
    (hKU : K ⊆ U) (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f U) (hne : ∃ s ∈ U, f s ≠ 0) :
    {s ∈ K | f s = 0}.Finite := by
  obtain ⟨s₀, hs₀, hfs₀⟩ := hne
  have hord : ∀ u ∈ U, analyticOrderAt f u ≠ ⊤ := fun u hu =>
    hf.analyticOrderAt_ne_top_of_isPreconnected hUc hs₀ hu
      (by rw [(hf s₀ hs₀).analyticOrderAt_eq_zero.2 hfs₀]; exact ENat.zero_ne_top)
  have hfK : AnalyticOnNhd ℂ f K := hf.mono hKU
  apply ((MeromorphicOn.divisor f K).finiteSupport hK).subset
  rintro u ⟨huK, hu0⟩
  rw [Function.mem_support, (divisor_ne_zero_of_zero hfK huK (hord u (hKU huK)) hu0).1]
  exact_mod_cast (divisor_ne_zero_of_zero hfK huK (hord u (hKU huK)) hu0).2

/-! ### Item 3: global factorisation of a finite zero set -/

/-! ### Item 5: the argument principle for an entire function -/

end RH.ArgumentPrinciple
