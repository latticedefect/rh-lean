-- GENERATED from new-physics/brandt_bridge/BrandtBridge/ArgumentPrinciple.lean @ 406163015 :: BrandtBridge.Bridge.ArgumentPrinciple.rectIntegral_mul_logDeriv_entire
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['mem_zero_of_mem_divisor_support'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_ArgumentPrinciple_rectIntegral_mul_logDeriv_entire.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_ArgumentPrinciple_divisor_ne_zero_of_zero', 'RH_ArgumentPrinciple_exists_factor_of_finite_divisor', 'RH_ArgumentPrinciple_finite_zeros_rect', 'RH_ArgumentPrinciple_openRect_eq', 'RH_ArgumentPrinciple_openRect_subset_rect', 'RH_ArgumentPrinciple_rectIntegral_mul_logDeriv_of_factor'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Theorems.Thm_RH_ArgumentPrinciple_divisor_ne_zero_of_zero
import Theorems.Thm_RH_ArgumentPrinciple_exists_factor_of_finite_divisor
import Theorems.Thm_RH_ArgumentPrinciple_finite_zeros_rect
import Theorems.Thm_RH_ArgumentPrinciple_openRect_eq
import Theorems.Thm_RH_ArgumentPrinciple_openRect_subset_rect
import Theorems.Thm_RH_ArgumentPrinciple_rectIntegral_mul_logDeriv_of_factor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.Order.Sub.Defs
import Mathlib.Algebra.Order.WithTop.Untop0
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Order.Lattice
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
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.LocallyFinsupp
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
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

/-! ### Item 5: the argument principle for an entire function -/

private lemma mem_zero_of_mem_divisor_support {V : Set ℂ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f V) {u : ℂ}
    (hu : u ∈ (MeromorphicOn.divisor f V).support) : u ∈ V ∧ f u = 0 := by
  have huV : u ∈ V := (MeromorphicOn.divisor f V).supportWithinDomain hu
  refine ⟨huV, ?_⟩
  by_contra h
  apply hu
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf huV, (hf u huV).analyticOrderAt_eq_zero.2 h]
  simp

/-- **Item 5 (argument principle for an entire function).** Let `f` be entire and not identically
zero, `h` complex differentiable on the closed rectangle with lower-left corner `z` and
upper-right corner `w`, and `f ≠ 0` on the boundary. Then
`∮_{∂R} h · f'/f = 2πi · Σ_{ρ ∈ R, f ρ = 0} ord_ρ(f) · h(ρ)`
(all these zeros lie in the open rectangle). -/
theorem _root_.P2MW.S_RH_ArgumentPrinciple_rectIntegral_mul_logDeriv_entire.solution {f h : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : ∃ s, f s ≠ 0) {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hbd : ∀ s ∈ bdry z w, f s ≠ 0) (hh : ∀ x ∈ rect z w, DifferentiableAt ℂ h x) :
    rectIntegral (fun s => h s * logDeriv f s) z w =
      2 * π * I * ∑ ρ ∈ (finite_zeros_rect hf hf0 z w).toFinset,
        (analyticOrderNatAt f ρ : ℂ) * h ρ := by
  classical
  set z' : ℂ := z - (1 + I) with hz'
  set w' : ℂ := w + (1 + I) with hw'
  have hre' : z'.re ≤ w'.re := by simp [z', w']; linarith
  have him' : z'.im ≤ w'.im := by simp [z', w']; linarith
  set V := openRect z' w' with hVdef
  have hVopen : IsOpen V := isOpen_Ioo.reProdIm isOpen_Ioo
  have hRV : rect z w ⊆ V := by
    intro x hx
    obtain ⟨h1, h2⟩ := hx
    rw [mem_preimage, uIcc_of_le hre, mem_Icc] at h1
    rw [mem_preimage, uIcc_of_le him, mem_Icc] at h2
    rw [hVdef, openRect_eq hre' him']
    refine ⟨?_, ?_⟩
    · rw [mem_preimage, mem_Ioo]; simp [z', w']; constructor <;> linarith
    · rw [mem_preimage, mem_Ioo]; simp [z', w']; constructor <;> linarith
  have hK : IsCompact (rect z' w') := isCompact_uIcc.reProdIm isCompact_uIcc
  have hfa : AnalyticOnNhd ℂ f univ := fun x _ => hf.analyticAt x
  have hfV : AnalyticOnNhd ℂ f V := hfa.mono (subset_univ _)
  obtain ⟨s₀, hs₀⟩ := hf0
  have hord : ∀ u, analyticOrderAt f u ≠ ⊤ := fun u =>
    hfa.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ s₀) (mem_univ u)
      (by rw [(hfa s₀ (mem_univ _)).analyticOrderAt_eq_zero.2 hs₀]; exact ENat.zero_ne_top)
  have hfin : (MeromorphicOn.divisor f V).support.Finite :=
    MeromorphicOn.divisor_support_finite_of_subset (hfa.mono (subset_univ _)).meromorphicOn hK
      (openRect_subset_rect z' w')
  obtain ⟨g, hg, hg0, hfac⟩ :=
    exists_factor_of_finite_divisor hVopen hfV (fun u _ => hord u) hfin
  have hρ : ∀ u ∈ hfin.toFinset, id u ∉ bdry z w := by
    intro u hu hb
    exact hbd u hb (mem_zero_of_mem_divisor_support hfV (hfin.mem_toFinset.1 hu)).2
  rw [rectIntegral_mul_logDeriv_of_factor hre him hfin.toFinset id (analyticOrderNatAt f) hρ
    (fun x hx => hfac x (hRV hx.1)) (fun x hx => hg x (hRV hx)) (fun x hx => hg0 x (hRV hx)) hh]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext u
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, id, mem_ofPred_eq]
  constructor
  · rintro ⟨hu, hin⟩
    refine ⟨openRect_subset_rect z w ?_, (mem_zero_of_mem_divisor_support hfV hu).2⟩
    rwa [openRect_eq hre him]
  · rintro ⟨huR, hu0⟩
    have huV := hRV huR
    refine ⟨?_, ?_⟩
    · rw [Function.mem_support, (divisor_ne_zero_of_zero hfV huV (hord u) hu0).1]
      exact_mod_cast (divisor_ne_zero_of_zero hfV huV (hord u) hu0).2
    · rw [← openRect_eq hre him]
      by_contra hno
      exact hbd u ⟨huR, hno⟩ hu0

end RH.ArgumentPrinciple
