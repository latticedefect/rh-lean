-- GENERATED from thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/MoebiusDoor.lean @ new-physics 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). solution for RHClose.MoebiusDoor.moebiusIntegral_eq_LSeries: inline helpers []; imports stubs ['abel_moebius', 'mertens_abs_le']; node hoisted out of namespace as `theorem solution`.
-- Do not edit; regenerate.
-- DRIFT PATCH (applied by the generator): Mathlib drift v4.28.0 -> v4.33.1: `Function.comp` no longer unfolds under simp; use `Function.comp_def`
import Definitions.Def_RHClose_MoebiusDoor
import Definitions.Def_RiemannHypothesis_Xi
import Definitions.Def_RiemannHypothesis_Zeros
import Theorems.Thm_RHClose_MoebiusDoor_abel_moebius
import Theorems.Thm_RHClose_MoebiusDoor_mertens_abs_le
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
end

end RHClose.MoebiusDoor

open RHClose RHClose.MoebiusDoor in
theorem solution {s : ℂ} (hs : 1 < s.re) :
    moebiusIntegral s = LSeries (fun n => (μ n : ℂ)) s := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; norm_num at hs
  have habel : ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, (μ n : ℂ) * (n : ℂ) ^ (-s) =
        (mertens (N : ℝ) : ℂ) * (N : ℂ) ^ (-s) +
          s * ∫ t in Set.Ioc (1 : ℝ) (N : ℝ), (mertens t : ℂ) * (t : ℂ) ^ (-s - 1) := by
    intro N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have := abel_moebius s hs0 (x := (N : ℝ)) hN1
    simpa [Nat.floor_natCast] using this
  have hLHS : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℂ) * (n : ℂ) ^ (-s)) atTop
      (𝓝 (LSeries (fun n => (μ n : ℂ)) s)) := by
    have hsum : LSeriesSummable (fun n => (μ n : ℂ)) s :=
      ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
    have htend := hsum.hasSum.tendsto_sum_nat
    have heqsum : ∀ N : ℕ, ∑ i ∈ Finset.range (N + 1), LSeries.term (fun n => (μ n : ℂ)) s i =
        ∑ n ∈ Finset.Icc 1 N, (μ n : ℂ) * (n : ℂ) ^ (-s) := by
      intro N
      have hrw : Finset.range (N + 1) = Finset.Icc 0 N := by
        ext k; simp only [Finset.mem_range, Finset.mem_Icc]; omega
      rw [hrw]
      have hset : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp), LSeries.term_zero, zero_add]
      apply Finset.sum_congr rfl
      intro n hn
      have hn0 : n ≠ 0 := by simp at hn; omega
      rw [LSeries.term_of_ne_zero hn0, Complex.cpow_neg, div_eq_mul_inv]
    have hcomp : Tendsto (fun N : ℕ => N + 1) atTop atTop := tendsto_add_atTop_nat 1
    exact (htend.comp hcomp).congr heqsum
  have hBoundary : Tendsto (fun N : ℕ => (mertens (N : ℝ) : ℂ) * (N : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hb : ∀ᶠ N : ℕ in atTop,
        ‖(mertens (N : ℝ) : ℂ) * (N : ℂ) ^ (-s)‖ ≤ (N : ℝ) ^ (1 - s.re) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hNpos : 0 < N := by omega
      have h0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hNpos]
      have hre : (-s).re = -(s.re) := by simp
      rw [hre]
      have hb1 : ‖(mertens (N : ℝ) : ℂ)‖ ≤ (N : ℝ) := by
        rw [Complex.norm_intCast]; exact mertens_abs_le hN1
      have hexp : (1 : ℝ) + (-(s.re)) = 1 - s.re := by ring
      have heq1 := Real.rpow_add h0 1 (-(s.re))
      rw [hexp, Real.rpow_one] at heq1
      calc ‖(mertens (N : ℝ) : ℂ)‖ * (N : ℝ) ^ (-(s.re)) ≤ (N : ℝ) * (N : ℝ) ^ (-(s.re)) :=
            mul_le_mul_of_nonneg_right hb1 (Real.rpow_nonneg h0.le _)
        _ = (N : ℝ) ^ (1 - s.re) := heq1.symm
    have hzero : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - s.re)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (-(s.re - 1))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      have h2 : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have := h1.comp h2
      simpa [Function.comp_def, show -(s.re - 1) = 1 - s.re by ring] using this
    exact squeeze_zero_norm' hb hzero
  have hIntOn : IntegrableOn (fun t : ℝ => (mertens t : ℂ) * (t : ℂ) ^ (-s - 1)) (Set.Ioi (1 : ℝ)) := by
    have hmeas : Measurable (fun t : ℝ => (mertens t : ℂ)) := by
      have hg : Measurable (fun m : ℕ => ((∑ n ∈ Finset.Icc 1 m, μ n : ℤ) : ℂ)) :=
        measurable_from_nat
      have hf : Measurable (fun t : ℝ => ⌊t⌋₊) := Nat.measurable_floor
      exact hg.comp hf
    have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (Set.Ioi (1 : ℝ)) := by
      intro t ht
      have ht1 : (1 : ℝ) < t := ht
      exact (continuousAt_ofReal_cpow_const t (-s - 1) (Or.inr (by linarith))).continuousWithinAt
    have hmeas2 : AEStronglyMeasurable (fun t : ℝ => (mertens t : ℂ) * (t : ℂ) ^ (-s - 1))
        (volume.restrict (Set.Ioi (1 : ℝ))) :=
      (hmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul
        (hcont.aestronglyMeasurable measurableSet_Ioi)
    have hb2 : (-s - 1).re = -(s.re) - 1 := by simp
    have hbdd : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))),
        ‖(mertens t : ℂ) * (t : ℂ) ^ (-s - 1)‖ ≤ t ^ (-(s.re)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : (1 : ℝ) < t := ht
      have h0 : (0 : ℝ) < t := by linarith
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos h0, hb2]
      have hb1 : ‖(mertens t : ℂ)‖ ≤ t := by
        rw [Complex.norm_intCast]; exact mertens_abs_le ht1.le
      have hexp : (1 : ℝ) + (-(s.re) - 1) = -(s.re) := by ring
      have heq1 := Real.rpow_add h0 1 (-(s.re) - 1)
      rw [hexp, Real.rpow_one] at heq1
      calc ‖(mertens t : ℂ)‖ * t ^ (-(s.re) - 1) ≤ t * t ^ (-(s.re) - 1) :=
            mul_le_mul_of_nonneg_right hb1 (Real.rpow_nonneg h0.le _)
        _ = t ^ (-(s.re)) := heq1.symm
    have hg : Integrable (fun t : ℝ => t ^ (-(s.re))) (volume.restrict (Set.Ioi (1 : ℝ))) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    exact hg.mono' hmeas2 hbdd
  have hIntegral : Tendsto (fun N : ℕ => s * ∫ t in Set.Ioc (1 : ℝ) (N : ℝ),
        (mertens t : ℂ) * (t : ℂ) ^ (-s - 1)) atTop (𝓝 (moebiusIntegral s)) := by
    unfold moebiusIntegral
    apply Tendsto.const_mul
    have h1 := intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hIntOn
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h2 : (fun N : ℕ => ∫ t in (1 : ℝ)..(N : ℝ), (mertens t : ℂ) * (t : ℂ) ^ (-s - 1)) =ᶠ[atTop]
        (fun N : ℕ => ∫ t in Set.Ioc (1 : ℝ) (N : ℝ), (mertens t : ℂ) * (t : ℂ) ^ (-s - 1)) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      rw [intervalIntegral.integral_of_le hN1]
    exact h1.congr' h2
  have hRHS : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℂ) * (n : ℂ) ^ (-s)) atTop
      (𝓝 (moebiusIntegral s)) := by
    have hsum := hBoundary.add hIntegral
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (habel N hN).symm
  exact tendsto_nhds_unique hRHS hLHS