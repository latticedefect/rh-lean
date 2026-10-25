-- GENERATED from thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/MoebiusDoor.lean @ new-physics 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). solution for RHClose.MoebiusDoor.abel_moebius: inline helpers ['mertens_eq_sum_Icc_zero']; imports stubs []; node hoisted out of namespace as `theorem solution`.
-- Do not edit; regenerate.
import Definitions.Def_RHClose_MoebiusDoor
import Definitions.Def_RiemannHypothesis_Xi
import Definitions.Def_RiemannHypothesis_Zeros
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

/-- `M(t) = Σ_{k=0}^{⌊t⌋} μ(k)` (the `k = 0` term vanishes, so this agrees with `mertens`;
stated this way to match the sum convention of `sum_mul_eq_sub_integral_mul₀`). -/
theorem mertens_eq_sum_Icc_zero (t : ℝ) :
    (mertens t : ℂ) = ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (μ k : ℂ) := by
  unfold mertens
  push_cast
  have hset : Finset.Icc 0 ⌊t⌋₊ = insert 0 (Finset.Icc 1 ⌊t⌋₊) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hset, Finset.sum_insert (by simp)]
  simp
end

end RHClose.MoebiusDoor

open RHClose RHClose.MoebiusDoor in
theorem solution (s : ℂ) (hs0 : s ≠ 0) {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℂ) * (n : ℂ) ^ (-s) =
      (mertens x : ℂ) * (x : ℂ) ^ (-s) +
        s * ∫ t in Set.Ioc (1 : ℝ) x, (mertens t : ℂ) * (t : ℂ) ^ (-s - 1) := by
  have hlhs : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℂ) * (n : ℂ) ^ (-s) =
      ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (n : ℂ) ^ (-s) * (μ n : ℂ) := by
    have hset : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp)]
    simp [mul_comm]
  rw [hlhs]
  have hf_diff : ∀ t ∈ Set.Icc (1 : ℝ) x, DifferentiableAt ℝ (fun t : ℝ => (t : ℂ) ^ (-s)) t := by
    intro t ht
    have ht0 : t ≠ 0 := by have := ht.1; linarith
    exact (hasDerivAt_ofReal_cpow_const ht0 (neg_ne_zero.mpr hs0)).differentiableAt
  have heqOn : Set.EqOn (deriv (fun t : ℝ => (t : ℂ) ^ (-s)))
      (fun t => -s * (t : ℂ) ^ (-s - 1)) (Set.Icc (1 : ℝ) x) := by
    intro t ht
    have ht0 : t ≠ 0 := by have := ht.1; linarith
    exact Complex.deriv_ofReal_cpow_const ht0 (neg_ne_zero.mpr hs0)
  have hcont : ContinuousOn (fun t : ℝ => -s * (t : ℂ) ^ (-s - 1)) (Set.Icc (1 : ℝ) x) := by
    intro t ht
    have ht0 : t ≠ 0 := by have := ht.1; linarith
    have h1 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-s - 1)) t :=
      continuousAt_ofReal_cpow_const t (-s - 1) (Or.inr ht0)
    exact ContinuousAt.continuousWithinAt (Filter.Tendsto.const_mul (-s) h1)
  have hf_int : IntegrableOn (deriv (fun t : ℝ => (t : ℂ) ^ (-s))) (Set.Icc (1 : ℝ) x) :=
    (ContinuousOn.integrableOn_compact isCompact_Icc hcont).congr_fun_ae
      (Filter.EventuallyEq.symm (ae_restrict_of_forall_mem measurableSet_Icc heqOn))
  have key := sum_mul_eq_sub_integral_mul₀ (f := fun t : ℝ => (t : ℂ) ^ (-s))
    (c := fun n : ℕ => (μ n : ℂ)) (by simp) x hf_diff hf_int
  simp only [Complex.ofReal_natCast] at key
  rw [key]
  have heqI : ∫ t in Set.Ioc (1 : ℝ) x, deriv (fun t : ℝ => (t : ℂ) ^ (-s)) t *
        ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (μ k : ℂ) =
      ∫ t in Set.Ioc (1 : ℝ) x, -s * ((mertens t : ℂ) * (t : ℂ) ^ (-s - 1)) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    have ht1 : (1 : ℝ) < t := ht.1
    have ht0 : t ≠ 0 := by linarith
    rw [Complex.deriv_ofReal_cpow_const ht0 (neg_ne_zero.mpr hs0), ← mertens_eq_sum_Icc_zero]
    ring
  rw [heqI, MeasureTheory.integral_const_mul, ← mertens_eq_sum_Icc_zero]
  ring