-- GENERATED from thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/MoebiusDoor.lean @ new-physics 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). solution for RHClose.MoebiusDoor.rh_of_mertensSqrt: inline helpers ['nontrivialZero_one_sub', 'riemannZeta_ne_zero_of_half_lt_re']; imports stubs ['xi_zero_iff', 'zeta_mul_moebiusIntegral_eq_one']; node hoisted out of namespace as `theorem solution`.
-- Do not edit; regenerate.
import Definitions.Def_RHClose_MoebiusDoor
import Definitions.Def_RiemannHypothesis_Xi
import Definitions.Def_RiemannHypothesis_Zeros
import Theorems.Thm_RHClose_MoebiusDoor_zeta_mul_moebiusIntegral_eq_one
import Theorems.Thm_RiemannHypothesis_Xi_xi_zero_iff
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Basic
open Complex Filter Topology MeasureTheory
open scoped ArithmeticFunction.Moebius


namespace RHClose.MoebiusDoor

open Complex Filter Topology MeasureTheory
open scoped ArithmeticFunction.Moebius

noncomputable section

/-- **No zeros of `ζ` in `½ < Re s < 1` under `MertensSqrt`.** -/
theorem riemannZeta_ne_zero_of_half_lt_re (h : MertensSqrt) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s.re < 1) :
    riemannZeta s ≠ 0 := by
  intro hz
  have hs1' : s ≠ 1 := by intro he; rw [he] at hs1; norm_num at hs1
  have := zeta_mul_moebiusIntegral_eq_one h hs hs1'
  rw [hz, zero_mul] at this
  exact absurd this (by norm_num)

/-- A nontrivial zero reflects to a nontrivial zero: `xi (1 - s) = xi s` and `Xi.xi_zero_iff`. -/
theorem nontrivialZero_one_sub {s : ℂ} (hs : RiemannHypothesis.IsNontrivialZero s) :
    RiemannHypothesis.IsNontrivialZero (1 - s) := by
  have hone_sub : RiemannHypothesis.Xi.xi (1 - s) = RiemannHypothesis.Xi.xi s := by
    unfold RiemannHypothesis.Xi.xi
    rw [completedRiemannZeta₀_one_sub]
    ring
  rw [← RiemannHypothesis.Xi.xi_zero_iff] at hs
  rw [← RiemannHypothesis.Xi.xi_zero_iff, hone_sub]
  exact hs
end

end RHClose.MoebiusDoor

open RHClose RHClose.MoebiusDoor in
theorem solution (h : MertensSqrt) : RiemannHypothesis.RiemannHypothesis := by
  intro s hs
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have hs' := nontrivialZero_one_sub hs
    have hre' : (1 - s).re = 1 - s.re := by simp
    have h1 : 1 / 2 < (1 - s).re := by rw [hre']; linarith
    have h2 : (1 - s).re < 1 := by rw [hre']; linarith [hs.2.1]
    exact riemannZeta_ne_zero_of_half_lt_re h h1 h2 hs'.1
  · exact heq
  · exfalso
    exact riemannZeta_ne_zero_of_half_lt_re h hgt hs.2.2 hs.1