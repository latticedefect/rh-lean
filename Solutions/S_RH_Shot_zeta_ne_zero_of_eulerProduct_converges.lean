-- GENERATED from dag/plans/2026-10-29_closing_shot.md@99066a1 §4 :: RH.Shot.zeta_ne_zero_of_eulerProduct_converges
-- (intake copy intake/raw/plans_2026-10-29/closing_shot/S04_EulerDoor.lean: the plan's code block verbatim; compiled at the pin as module Plans.ClosingShot.S04_EulerDoor = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Shot_zeta_ne_zero_of_eulerProduct_converges.solution`;
-- 4 inline helper(s) kept `private` in their source namespaces: ['eulerPartial', 'eulerPartial_differentiable', 'eulerPartial_tendsto_inv', 'mul_zeta_eq_one_on'];
-- node dependencies imported as their Theorems/ stubs: ['RH_Shot_riemannZeta_ne_zero_of_real']; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Theorems.Thm_RH_Shot_riemannZeta_ne_zero_of_real
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Lattice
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
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

section

open Filter Topology

namespace RH.Shot

private noncomputable def eulerPartial (N : ℕ) (s : ℂ) : ℂ := ∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-s))

private lemma eulerPartial_differentiable (N : ℕ) : Differentiable ℂ (eulerPartial N) := by
  have he : eulerPartial N = ∏ p ∈ N.primesBelow, (fun s : ℂ => 1 - (p : ℂ) ^ (-s)) := by
    funext s; simp [eulerPartial, Finset.prod_apply]
  rw [he]
  intro s
  apply DifferentiableAt.finset_prod
  intro p hp
  have hp0 : (p : ℂ) ≠ 0 := by
    have := (Nat.prime_of_mem_primesBelow hp).pos; exact_mod_cast this.ne'
  exact ((differentiableAt_id.neg).const_cpow (Or.inl hp0)).const_sub 1

private lemma eulerPartial_tendsto_inv {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N => eulerPartial N s) atTop (𝓝 (riemannZeta s)⁻¹) := by
  have h := (riemannZeta_eulerProduct hs).inv₀ (riemannZeta_ne_zero_of_one_lt_re hs)
  refine h.congr (fun N => ?_)
  unfold eulerPartial
  rw [Finset.prod_inv_distrib, inv_inv]

/-- On a preconnected open set inside `Re s > 1/2` that avoids `1` and meets `Re s > 1`, the limit `g` of
the partial Euler products satisfies `g · ζ = 1`. -/
private lemma mul_zeta_eq_one_on {g : ℂ → ℂ} {V : Set ℂ}
    (hconv : TendstoLocallyUniformlyOn eulerPartial g atTop {s : ℂ | 1 / 2 < s.re})
    (hVo : IsOpen V) (hVc : IsPreconnected V) (hVU : V ⊆ {s : ℂ | 1 / 2 < s.re}) (hV1 : (1 : ℂ) ∉ V)
    {z₀ : ℂ} (hz₀ : z₀ ∈ V) (hz₀re : 1 < z₀.re) : Set.EqOn (fun s => g s * riemannZeta s) 1 V := by
  have hUo : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hg : DifferentiableOn ℂ g {s : ℂ | 1 / 2 < s.re} :=
    hconv.differentiableOn (Eventually.of_forall fun N => (eulerPartial_differentiable N).differentiableOn) hUo
  have hζ : DifferentiableOn ℂ riemannZeta V := fun s hs =>
    (differentiableAt_riemannZeta (fun h => hV1 (h ▸ hs))).differentiableWithinAt
  have hA : AnalyticOnNhd ℂ (fun s => g s * riemannZeta s) V :=
    ((hg.mono hVU).mul hζ).analyticOnNhd hVo
  have hB : AnalyticOnNhd ℂ (1 : ℂ → ℂ) V := analyticOnNhd_const
  refine hA.eqOn_of_preconnected_of_eventuallyEq hB hVc hz₀ ?_
  have hW : IsOpen ({s : ℂ | 1 < s.re} ∩ V) := (isOpen_lt continuous_const Complex.continuous_re).inter hVo
  filter_upwards [hW.mem_nhds ⟨hz₀re, hz₀⟩] with s hs
  have hsU : s ∈ {s : ℂ | 1 / 2 < s.re} := hVU hs.2
  have hlim := hconv.tendsto_at hsU
  have hgs : g s = (riemannZeta s)⁻¹ := tendsto_nhds_unique hlim (eulerPartial_tendsto_inv hs.1)
  simp only [Pi.one_apply, hgs]
  exact inv_mul_cancel₀ (riemannZeta_ne_zero_of_one_lt_re hs.1)

/-- **The Euler-product door.** If the partial Euler products `∏_{p<N}(1 − p^{−s})` converge locally uniformly
on `Re s > 1/2`, then `ζ(s) ≠ 0` for every `Re s > 1/2`. -/
theorem _root_.P2MW.S_RH_Shot_zeta_ne_zero_of_eulerProduct_converges.solution {g : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn eulerPartial g atTop {s : ℂ | 1 / 2 < s.re})
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by
  rcases lt_trichotomy s.im 0 with him | him | him
  · -- lower quadrant
    have hV := mul_zeta_eq_one_on (V := {s : ℂ | 1 / 2 < s.re ∧ s.im < 0}) hconv
      ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_im continuous_const))
      (Convex.isPreconnected ((convex_halfSpace_re_gt _).inter (convex_halfSpace_im_lt _)))
      (fun s hs => hs.1) (fun h => by simp at h) (z₀ := 2 - Complex.I) (by simp <;> norm_num) (by simp)
    have := hV ⟨hs, him⟩
    intro hz; simp [hz] at this
  · -- the real axis
    have hsr : s = (s.re : ℂ) := Complex.ext (by simp) (by simp [him])
    by_cases h1 : 1 ≤ s.re
    · exact riemannZeta_ne_zero_of_one_le_re h1
    · rw [hsr]; exact RH.Shot.riemannZeta_ne_zero_of_real s.re (by linarith) (by linarith)
  · -- upper quadrant
    have hV := mul_zeta_eq_one_on (V := {s : ℂ | 1 / 2 < s.re ∧ 0 < s.im}) hconv
      ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_const Complex.continuous_im))
      (Convex.isPreconnected ((convex_halfSpace_re_gt _).inter (convex_halfSpace_im_gt _)))
      (fun s hs => hs.1) (fun h => by simp at h) (z₀ := 2 + Complex.I) (by simp <;> norm_num) (by simp)
    have := hV ⟨hs, him⟩
    intro hz; simp [hz] at this

end RH.Shot

end
