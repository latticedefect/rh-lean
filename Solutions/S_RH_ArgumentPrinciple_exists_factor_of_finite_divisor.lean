-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ArgumentPrinciple.lean @ 406163015 :: BrandtBridge.Bridge.ArgumentPrinciple.exists_factor_of_finite_divisor
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_ArgumentPrinciple_exists_factor_of_finite_divisor.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.Order.WithTop.Untop0
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Notation
import Mathlib.Order.TypeTags
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.LocallyFinsupp
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.NhdsWithin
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

/-! ### Item 3: global factorisation of a finite zero set -/

/-- **Item 3.** Let `f` be analytic on an open set `V`, of finite order at every point of `V`, with
finitely many zeros in `V` (finite divisor support). Then `f = (∏_{u ∈ Z} (s - u)^{ord_u f}) · g`
near every point of `V`, where `Z` is the (finite) support of the divisor, i.e. the zero set of
`f` in `V`, and `g` is analytic and zero-free on `V`. Built on Mathlib's
`MeromorphicOn.extract_zeros_poles`. -/
theorem _root_.P2MW.S_RH_ArgumentPrinciple_exists_factor_of_finite_divisor.solution {V : Set ℂ} {f : ℂ → ℂ} (hV : IsOpen V)
    (hf : AnalyticOnNhd ℂ f V) (hord : ∀ u ∈ V, analyticOrderAt f u ≠ ⊤)
    (hfin : (MeromorphicOn.divisor f V).support.Finite) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g V ∧ (∀ u ∈ V, g u ≠ 0) ∧
      ∀ x ∈ V, f =ᶠ[𝓝 x]
        fun s => (∏ u ∈ hfin.toFinset, (s - u) ^ analyticOrderNatAt f u) * g s := by
  have hmero : MeromorphicOn f V := hf.meromorphicOn
  have hord' : ∀ u : V, meromorphicOrderAt f u ≠ ⊤ := fun u => by
    rw [(hf u u.2).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt (hord u u.2)]
    simp
  obtain ⟨g, hg, hg0, heq⟩ := hmero.extract_zeros_poles hord' hfin
  refine ⟨g, hg, fun u hu => hg0 ⟨u, hu⟩, fun x hx => ?_⟩
  have hφ : (∏ᶠ u, (· - u) ^ MeromorphicOn.divisor f V u) =
      fun s => ∏ u ∈ hfin.toFinset, (s - u) ^ analyticOrderNatAt f u := by
    rw [Function.FactorizedRational.finprod_eq_fun hfin]
    ext s
    rw [finprod_eq_prod_of_mulSupport_subset (s := hfin.toFinset)]
    · refine Finset.prod_congr rfl fun u hu => ?_
      have huV : u ∈ V := (MeromorphicOn.divisor f V).supportWithinDomain (hfin.mem_toFinset.1 hu)
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf huV,
        ← Nat.cast_analyticOrderNatAt (hord u huV)]
      simp
    · intro u hu
      rw [Function.mem_mulSupport] at hu
      rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
      intro h; apply hu; simp [h]
  rw [hφ] at heq
  -- pass from `codiscreteWithin V` to a neighbourhood of `x`
  have hNE : f =ᶠ[𝓝[≠] x] fun s => (∏ u ∈ hfin.toFinset, (s - u) ^ analyticOrderNatAt f u) * g s := by
    have h1 := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 heq) x hx
    have h2 : ∀ᶠ y in 𝓝[≠] x, y ∈ V := eventually_nhdsWithin_of_eventually_nhds (hV.mem_nhds hx)
    filter_upwards [h1, h2] with y hy1 hy2
    exact hy1.resolve_right (fun h => h hy2)
  have hA : AnalyticAt ℂ (fun s => (∏ u ∈ hfin.toFinset, (s - u) ^ analyticOrderNatAt f u) * g s) x :=
    (Finset.analyticAt_fun_prod _ fun u _ => by fun_prop).mul (hg x hx)
  exact ((hf x hx).frequently_eq_iff_eventually_eq hA).1 hNE.frequently

/-! ### Item 5: the argument principle for an entire function -/

end RH.ArgumentPrinciple
