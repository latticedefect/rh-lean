-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ArgumentPrinciple.lean @ 406163015 :: BrandtBridge.Bridge.ArgumentPrinciple.divisor_ne_zero_of_zero
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_ArgumentPrinciple_divisor_ne_zero_of_zero.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.WithTop.Untop0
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
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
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

lemma _root_.P2MW.S_RH_ArgumentPrinciple_divisor_ne_zero_of_zero.solution {V : Set ℂ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f V) {u : ℂ}
    (hu : u ∈ V) (hord : analyticOrderAt f u ≠ ⊤) (h0 : f u = 0) :
    MeromorphicOn.divisor f V u = analyticOrderNatAt f u ∧ analyticOrderNatAt f u ≠ 0 := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hu, ← Nat.cast_analyticOrderNatAt hord]
  refine ⟨by simp, ?_⟩
  intro h
  have : analyticOrderAt f u ≠ 0 := (hf u hu).analyticOrderAt_ne_zero.2 h0
  rw [← Nat.cast_analyticOrderNatAt hord, h] at this
  exact this rfl

/-! ### Item 3: global factorisation of a finite zero set -/

/-! ### Item 5: the argument principle for an entire function -/

end RH.ArgumentPrinciple
