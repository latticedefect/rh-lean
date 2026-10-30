-- GENERATED from dag/plans/2026-10-29_closing_shot.md@99066a1 §11 :: RH.Shot.weil_rect
-- (intake copy intake/raw/plans_2026-10-29/closing_shot/S11_WeilRect.lean: the plan's code block verbatim; compiled at the pin as module Plans.ClosingShot.S11_WeilRect = the
-- config preamble + the copy) with helpers from closing_shot/S10_ZetaExplicit.lean.
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Shot_weil_rect.solution`;
-- 5 inline helper(s) kept `private` in their source namespaces: ['xi_differentiable', 'xi_zero', 'zeta_explicit_formula_rect', 'xi_ne_top', 'testH_apply'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: ['Def_RH_Shot_TestH', 'Def_RH_Shot_Xi'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Definitions.Def_RH_Shot_TestH
import Definitions.Def_RH_Shot_Xi
import Theorems.Thm_RH_ArgumentPrinciple_divisor_ne_zero_of_zero
import Theorems.Thm_RH_ArgumentPrinciple_finite_zeros_rect
import Theorems.Thm_RH_ArgumentPrinciple_two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Function
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.LocallyFinsupp
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

section

open Complex RH.ArgumentPrinciple

namespace RH.Shot

private lemma xi_differentiable : Differentiable ℂ xi := by
  unfold xi
  exact ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add_const 1

private lemma xi_zero : xi 0 = 1 := by simp [xi]

/-- **ζ's explicit formula, zero side, from the sealed argument principle.** For any rectangle whose boundary avoids
the zeros of `ξ` and any `h` holomorphic on it, `(2πi)⁻¹ ∮ h · ξ'/ξ = Σ_{ρ ∈ rect} ord_ρ(ξ) · h(ρ)`. -/
private theorem zeta_explicit_formula_rect {h : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hbd : ∀ s ∈ bdry z w, xi s ≠ 0) (hh : ∀ x ∈ rect z w, DifferentiableAt ℂ h x) :
    (2 * (Real.pi : ℂ) * I)⁻¹ * rectIntegral (fun s => h s * logDeriv xi s) z w =
      ∑ ρ ∈ (finite_zeros_rect xi_differentiable ⟨0, by rw [xi_zero]; exact one_ne_zero⟩ z w).toFinset,
        (analyticOrderNatAt xi ρ : ℂ) * h ρ :=
  two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire xi_differentiable ⟨0, by rw [xi_zero]; exact one_ne_zero⟩ hre him hbd hh

end RH.Shot

end

section

open Complex RH.ArgumentPrinciple

namespace RH.Shot

private lemma xi_ne_top (u : ℂ) : analyticOrderAt xi u ≠ ⊤ := by
  have hA : AnalyticOnNhd ℂ xi Set.univ := xi_differentiable.differentiableOn.analyticOnNhd isOpen_univ
  refine hA.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ u) ?_
  rw [(hA 0 (Set.mem_univ 0)).analyticOrderAt_eq_zero.mpr (by rw [xi_zero]; exact one_ne_zero)]
  exact ENat.zero_ne_top

private lemma testH_apply (p : Polynomial ℂ) (s : ℂ) :
    testH p s = p.eval s * starRingEnd ℂ (p.eval (1 - starRingEnd ℂ s)) := by
  unfold testH
  congr 1
  rw [Polynomial.eval_map, show (1 - s) = starRingEnd ℂ (1 - starRingEnd ℂ s) by simp,
    Polynomial.eval₂_at_apply]

/-- **Weil's criterion for ζ on a rectangle.** If the rectangle is closed under `ρ ↦ 1 − conj ρ` on the zeros of ξ, its
boundary avoids them, and the explicit-formula pairing `Re (2πi)⁻¹ ∮ H_p · ξ'/ξ ≥ 0` for every polynomial `p`, then every
zero of ξ in the rectangle has real part `1/2`. -/
theorem _root_.P2MW.S_RH_Shot_weil_rect.solution {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hbd : ∀ s ∈ bdry z w, xi s ≠ 0)
    (hsym : ∀ ρ ∈ rect z w, xi ρ = 0 → (1 - starRingEnd ℂ ρ) ∈ rect z w ∧ xi (1 - starRingEnd ℂ ρ) = 0)
    (hpos : ∀ p : Polynomial ℂ,
      0 ≤ ((2 * (Real.pi : ℂ) * I)⁻¹ * rectIntegral (fun s => testH p s * logDeriv xi s) z w).re)
    {ρ : ℂ} (hρ : ρ ∈ rect z w) (hz : xi ρ = 0) : ρ.re = 1 / 2 := by
  by_contra hne
  set σρ := 1 - starRingEnd ℂ ρ with hσ
  have hσne : σρ ≠ ρ := by
    intro h; apply hne
    have := congrArg Complex.re h; simp [hσ] at this; linarith
  set Z := (finite_zeros_rect xi_differentiable ⟨0, by rw [xi_zero]; exact one_ne_zero⟩ z w).toFinset with hZ
  have hmem : ∀ u, u ∈ Z ↔ u ∈ rect z w ∧ xi u = 0 := fun u => by simp [hZ]
  have hρZ : ρ ∈ Z := (hmem ρ).2 ⟨hρ, hz⟩
  have hσZ : σρ ∈ Z := (hmem σρ).2 (hsym ρ hρ hz)
  -- Lagrange: p(ρ) = 1, p(σρ) = −1, p = 0 on the other zeros
  set v : ℂ → ℂ := fun u => if u = ρ then 1 else if u = σρ then -1 else 0 with hv
  set p : Polynomial ℂ := Lagrange.interpolate Z id v with hp
  have hpZ : ∀ u ∈ Z, p.eval u = v u := fun u hu => by
    show Polynomial.eval u (Lagrange.interpolate Z id v) = v u
    exact Lagrange.eval_interpolate_at_node v (Set.injOn_id _) hu
  have hσσ : ∀ u : ℂ, 1 - starRingEnd ℂ (1 - starRingEnd ℂ u) = u := fun u => by simp
  have hHZ : ∀ u ∈ Z, testH p u = if u = ρ ∨ u = σρ then -1 else 0 := by
    intro u hu
    have hu' := (hmem u).1 hu
    have hsu : (1 - starRingEnd ℂ u) ∈ Z := (hmem _).2 (hsym u hu'.1 hu'.2)
    rw [testH_apply, hpZ u hu, hpZ _ hsu]
    have hsσ : 1 - starRingEnd ℂ σρ = ρ := by rw [hσ]; exact hσσ ρ
    by_cases h1 : u = ρ
    · rw [h1, ← hσ]; simp only [hv, if_pos rfl, if_neg hσne, if_pos rfl]; simp
    · by_cases h2 : u = σρ
      · rw [h2, hsσ]; simp only [hv, if_neg hσne, if_pos rfl]; simp
      · have h3 : 1 - starRingEnd ℂ u ≠ ρ := fun h => h2 (by rw [hσ, ← h, hσσ])
        simp only [hv, if_neg h1, if_neg h2]; simp [h1, h2]
  have hEF := zeta_explicit_formula_rect (h := testH p) hre him hbd (fun x _ => by
    unfold testH; fun_prop)
  have hsum : ∑ u ∈ Z, (analyticOrderNatAt xi u : ℂ) * testH p u
      = -((analyticOrderNatAt xi ρ : ℂ) + (analyticOrderNatAt xi σρ : ℂ)) := by
    rw [Finset.sum_eq_add_of_mem ρ σρ hρZ hσZ hσne.symm (fun u hu hne' => by
      rw [hHZ u hu, if_neg (by push Not; exact hne')]; simp)]
    rw [hHZ ρ hρZ, hHZ σρ hσZ]; simp; ring
  have hord : ∀ u ∈ Z, 1 ≤ analyticOrderNatAt xi u := fun u hu => by
    have hu' := (hmem u).1 hu
    have := (divisor_ne_zero_of_zero (V := Set.univ)
      (xi_differentiable.differentiableOn.analyticOnNhd isOpen_univ) (Set.mem_univ u) (xi_ne_top u) hu'.2).2
    omega
  have := hpos p
  rw [hEF, hsum] at this
  have h1 := hord ρ hρZ; have h2 := hord σρ hσZ
  simp at this
  have : (1 : ℝ) ≤ analyticOrderNatAt xi ρ := by exact_mod_cast h1
  have : (1 : ℝ) ≤ analyticOrderNatAt xi σρ := by exact_mod_cast h2
  linarith

end RH.Shot

end
