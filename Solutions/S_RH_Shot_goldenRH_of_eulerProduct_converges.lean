-- GENERATED from dag/plans/2026-10-29_closing_shot.md@99066a1 §5 :: RH.Shot.goldenRH_of_eulerProduct_converges
-- (intake copy intake/raw/plans_2026-10-29/closing_shot/S05_GoldenDoor.lean: the plan's code block verbatim; compiled at the pin as module Plans.ClosingShot.S05_GoldenDoor = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Shot_goldenRH_of_eulerProduct_converges.solution`;
-- 7 inline helper(s) kept `private` in their source namespaces: ['slit', 'slit_isOpen', 'slit_isPreconnected', 'goldenPartial', 'goldenPartial_differentiable', 'goldenPartial_tendsto', 'chi5_ne_one'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Golden_Chi5
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Basic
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
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Norm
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
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Parity
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.MulChar.Basic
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
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

section

open Filter Topology Set

namespace RH.Shot

private def slit : Set ℂ := {s : ℂ | 1 / 2 < s.re ∧ (s.im ≠ 0 ∨ s.re < 1)}

private lemma slit_isOpen : IsOpen slit :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_ne_fun Complex.continuous_im continuous_const).union
      (isOpen_lt Complex.continuous_re continuous_const))

private lemma slit_isPreconnected : IsPreconnected slit := by
  have ha : ((3 / 4 : ℝ) : ℂ) ∈ slit := ⟨by simp; norm_num, Or.inr (by simp; norm_num)⟩
  refine (StarConvex.isPathConnected ?_ ha).isConnected.isPreconnected
  intro z hz a b ha0 hb0 hab
  obtain ⟨hzre, hzim⟩ := hz
  have hre : (a • ((3 / 4 : ℝ) : ℂ) + b • z).re = a * (3 / 4) + b * z.re := by simp
  have him : (a • ((3 / 4 : ℝ) : ℂ) + b • z).im = b * z.im := by simp
  by_cases hb : b = 0
  · subst hb
    have : a = 1 := by linarith
    subst this
    refine ⟨by rw [hre]; norm_num, Or.inr (by rw [hre]; norm_num)⟩
  · have hbp : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb)
    refine ⟨?_, ?_⟩
    · rw [hre]; nlinarith [mul_pos hbp (sub_pos.2 hzre)]
    · rw [him, hre]
      rcases hzim with h | h
      · left; exact mul_ne_zero hb h
      · right; nlinarith [mul_pos hbp (sub_pos.2 h)]

private noncomputable def goldenPartial (N : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ N.primesBelow, ((1 - (p : ℂ) ^ (-s)) * (1 - RH.Golden.chi5 p * (p : ℂ) ^ (-s)))

private lemma goldenPartial_differentiable (N : ℕ) : Differentiable ℂ (goldenPartial N) := by
  have he : goldenPartial N = ∏ p ∈ N.primesBelow,
      (fun s : ℂ => (1 - (p : ℂ) ^ (-s)) * (1 - RH.Golden.chi5 p * (p : ℂ) ^ (-s))) := by
    funext s; simp [goldenPartial, Finset.prod_apply]
  rw [he]
  intro s
  apply DifferentiableAt.finset_prod
  intro p hp
  have hp0 : (p : ℂ) ≠ 0 := by
    have := (Nat.prime_of_mem_primesBelow hp).pos; exact_mod_cast this.ne'
  have hc : DifferentiableAt ℂ (fun s : ℂ => (p : ℂ) ^ (-s)) s :=
    (differentiableAt_id.neg).const_cpow (Or.inl hp0)
  exact (hc.const_sub 1).mul ((hc.const_mul _).const_sub 1)

private lemma goldenPartial_tendsto {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N => goldenPartial N s) atTop
      (𝓝 (riemannZeta s * DirichletCharacter.LFunction RH.Golden.chi5 s)⁻¹) := by
  have hz := riemannZeta_eulerProduct hs
  have hl := DirichletCharacter.LSeries_eulerProduct RH.Golden.chi5 hs
  rw [← DirichletCharacter.LFunction_eq_LSeries _ hs] at hl
  have hzne := riemannZeta_ne_zero_of_one_lt_re hs
  have hlne := DirichletCharacter.LFunction_ne_zero_of_one_le_re RH.Golden.chi5 (Or.inr (by
    intro h; rw [h] at hs; simp at hs)) hs.le
  have h := (hz.mul hl).inv₀ (mul_ne_zero hzne hlne)
  refine h.congr (fun N => ?_)
  unfold goldenPartial
  rw [← Finset.prod_mul_distrib]
  simp_rw [← mul_inv]
  rw [Finset.prod_inv_distrib, inv_inv]

private theorem chi5_ne_one : RH.Golden.chi5 ≠ 1 := by
  intro h
  have h2 : RH.Golden.chi5 (2 : ZMod 5) = -1 := by
    have : quadraticChar (ZMod 5) 2 = -1 := by
      rw [quadraticChar_neg_one_iff_not_isSquare]; decide
    simp [RH.Golden.chi5, this]
  rw [h, MulChar.one_apply (by decide)] at h2
  norm_num at h2

/-- **The golden Euler-product door.** If the golden partial Euler products `∏_{p<N}(1 − p^{−s})(1 − χ₅(p)p^{−s})`
(the product over the prime ideals of `ℤ[φ]` of `1 − N𝔭^{−s}`) converge locally uniformly on `Re s > 1/2`, then the
golden closure `GoldenRH` holds. -/
theorem _root_.P2MW.S_RH_Shot_goldenRH_of_eulerProduct_converges.solution {g : ℂ → ℂ}
    (hconv : TendstoLocallyUniformlyOn goldenPartial g atTop {s : ℂ | 1 / 2 < s.re}) :
    RH.Golden.GoldenRH := by
  intro s hs
  set F : ℂ → ℂ := fun s => riemannZeta s * DirichletCharacter.LFunction RH.Golden.chi5 s with hF
  by_cases hsl : s ∈ slit
  · have hUo : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hg : DifferentiableOn ℂ g {s : ℂ | 1 / 2 < s.re} :=
      hconv.differentiableOn (Eventually.of_forall fun N => (goldenPartial_differentiable N).differentiableOn) hUo
    have hFd : DifferentiableOn ℂ F slit := fun z hz => by
      have hz1 : z ≠ 1 := by
        rintro rfl; rcases hz.2 with h | h <;> simp at h
      exact ((differentiableAt_riemannZeta hz1).mul
        ((DirichletCharacter.differentiable_LFunction chi5_ne_one) z)).differentiableWithinAt
    have hA : AnalyticOnNhd ℂ (fun s => g s * F s) slit :=
      ((hg.mono (fun z hz => hz.1)).mul hFd).analyticOnNhd slit_isOpen
    have hEq := hA.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (1 : ℂ)))
      slit_isPreconnected (z₀ := 2 + Complex.I) ⟨by simp; norm_num, Or.inl (by simp)⟩ (by
        have hW : IsOpen ({s : ℂ | 1 < s.re} ∩ slit) :=
          (isOpen_lt continuous_const Complex.continuous_re).inter slit_isOpen
        filter_upwards [hW.mem_nhds ⟨by simp, ⟨by norm_num, Or.inl (by simp)⟩⟩] with z hz
        have hlim := hconv.tendsto_at (hz.2.1)
        have hgz : g z = (F z)⁻¹ := tendsto_nhds_unique hlim (goldenPartial_tendsto hz.1)
        have hFz : F z ≠ 0 := mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re hz.1)
          (DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (Or.inl chi5_ne_one) hz.1.le)
        simp only [hgz]; exact inv_mul_cancel₀ hFz)
    have := hEq hsl
    intro h0
    simp only [hF] at this
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  · have h1 : 1 ≤ s.re := by
      by_contra h; push Not at h; exact hsl ⟨hs, Or.inr h⟩
    exact mul_ne_zero (riemannZeta_ne_zero_of_one_le_re h1)
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (Or.inl chi5_ne_one) h1)

end RH.Shot

end
