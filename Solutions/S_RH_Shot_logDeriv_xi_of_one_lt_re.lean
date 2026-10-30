-- GENERATED from dag/plans/2026-10-29_closing_shot.md@99066a1 §13 D_right.lean :: RH.ShotScratch.logDeriv_xi_of_one_lt_re
-- (intake copy intake/raw/plans_2026-10-29/closing_shot/S13_D_right.lean: the plan's code block verbatim; compiled at the pin as module Plans.ClosingShot.S13_D_right = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Shot_logDeriv_xi_of_one_lt_re.solution`;
-- 1 inline helper(s) kept `private` in their source namespaces: ['xi_eq_of_re_pos'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Shot_Xi
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Defs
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
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs

section

open Complex RH.ArgumentPrinciple ComplexConjugate

namespace RH.Shot
open RH.Shot

private lemma xi_eq_of_re_pos (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xi s = s * (s - 1) * completedRiemannZeta s := by
  unfold xi
  rw [completedRiemannZeta_eq]
  field_simp [sub_ne_zero.mpr h1, sub_ne_zero.mpr (Ne.symm h1)]
  ring

open ArithmeticFunction in
/-- **Right-edge identity** (Re s > 1): `ξ'/ξ = 1/s + 1/(s−1) + Γℝ'/Γℝ − Σ Λ(n) n^{−s}`. -/
theorem _root_.P2MW.S_RH_Shot_logDeriv_xi_of_one_lt_re.solution {s : ℂ} (hs : 1 < s.re) :
    logDeriv xi s = 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s - LSeries (fun n => (Λ n : ℂ)) s := by
  have hre0 : 0 < s.re := by linarith
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs; linarith
  have hs1 : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
  have hΛ : ∀ u : ℂ, 0 < u.re → completedRiemannZeta u = Gammaℝ u * riemannZeta u := by
    intro u hu
    have hu0 : u ≠ 0 := fun h => by rw [h] at hu; simp at hu
    rw [riemannZeta_def_of_ne_zero hu0, mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hu)]
  -- ξ agrees near s with the product s(s−1)·Γℝ·ζ
  have hev : xi =ᶠ[nhds s] fun u => (u * (u - 1)) * (Gammaℝ u * riemannZeta u) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with u hu
    have hu : (1:ℝ) < u.re := hu
    have hu0 : u ≠ 0 := fun h => by rw [h] at hu; simp at hu; linarith
    have hu1 : u ≠ 1 := fun h => by rw [h] at hu; simp at hu
    rw [xi_eq_of_re_pos u hu0 hu1, hΛ u (by linarith)]
  have hld : logDeriv xi s = logDeriv (fun u => (u * (u - 1)) * (Gammaℝ u * riemannZeta u)) s := by
    simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hG0 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hre0
  have hζ0 : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hdG : DifferentiableAt ℂ Gammaℝ s := by
    have h2 : DifferentiableAt ℂ (fun u => ((Gammaℝ u)⁻¹)⁻¹) s :=
      DifferentiableAt.inv (h := fun u => (Gammaℝ u)⁻¹) (differentiable_Gammaℝ_inv s) (inv_ne_zero hG0)
    simpa only [inv_inv] using h2
  have hdζ : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  rw [hld, logDeriv_mul (f := fun u => u * (u - 1)) (g := fun u => Gammaℝ u * riemannZeta u) s
    (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) (mul_ne_zero hG0 hζ0) (by fun_prop) (hdG.mul hdζ),
    logDeriv_mul (f := fun u => u) (g := fun u => u - 1) s hs0 (sub_ne_zero.mpr hs1) (by fun_prop) (by fun_prop),
    logDeriv_mul (f := Gammaℝ) (g := riemannZeta) s hG0 hζ0 hdG hdζ, LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  simp only [logDeriv_apply]
  rw [deriv_sub_const, deriv_id'']
  ring

end RH.Shot

end
