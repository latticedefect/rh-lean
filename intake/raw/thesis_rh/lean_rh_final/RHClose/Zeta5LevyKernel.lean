import SpherePacking.ForMathlib.IntegrablePowMulExp
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import RHClose.verification.September21LevyKernelSeries

/-!
# Recover the full Lévy kernel from the ζ(5) proof's positive weight

The weight is the exact series in mo271/Zeta5, Apery/Weight.lean at
f19a1960609f7d38e7b63fd2acb05e6f60a7b741. Its definition and short positivity
proof are adapted here to the cached 4.28 imports. No irrationality input
or external proof hole is used.

Integrating the weight against a shifted cubic tail cancels the fourth
power in each exponential coefficient. The remaining geometric series is
the Bose kernel. The existing `tsum_levy_weight` then identifies the actual
archimedean jump kernel, at every positive translation.

Reuse: SpherePacking.ForMathlib.IntegrablePowMulExp; Mathlib Gamma integral
and Bochner sum/integral interchange; September21LevyKernelSeries.
Searches covered moment representation, Stieltjes, Gram integrals, cubic
exponential integrals and iterated derivatives in all five local corpora.
This is a kernel identity, not positivity of the complete Weil form.
-/

namespace RHClose.Zeta5LevyKernel

open MeasureTheory Set
open RHClose.PolyaKernelComparisonObstruction

noncomputable section

def weightSeries (y : ℝ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + 1)^4 * Real.exp (-(2 * Real.pi * ((n : ℝ)+1) * y))

def weight (y : ℝ) : ℝ := (2 * Real.pi)^4 * y^5 / 12 * weightSeries y

theorem summable_weight_terms {y : ℝ} (hy : 0 < y) :
    Summable (fun n : ℕ => ((n : ℝ)+1)^4 *
      Real.exp (-(2 * Real.pi * ((n : ℝ)+1) * y))) := by
  have h := Real.summable_pow_mul_exp_neg_nat_mul 4
    (r := 2 * Real.pi * y) (by positivity)
  have h2 := (summable_nat_add_iff 1).mpr h
  refine h2.congr fun n => ?_
  push_cast
  ring_nf

theorem weight_pos {y : ℝ} (hy : 0 < y) : 0 < weight y := by
  have hs : 0 < weightSeries y :=
    (summable_weight_terms hy).tsum_pos (fun n => by positivity) 0 (by positivity)
  unfold weight
  positivity

private theorem integral_cube_exp {b : ℝ} (hb : 0 < b) :
    (∫ t in Ioi (0 : ℝ), t^3 * Real.exp (-b*t)) = 6/b^4 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 4) (by norm_num) hb
  have hg : Real.Gamma (4 : ℝ) = 6 := by
    norm_num
  norm_num only [show (4 : ℝ)-1 = 3 by norm_num, hg] at h
  convert h using 1 <;> norm_num [Real.rpow_natCast] <;> ring

def tailTerm (a : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (2 * Real.pi * ((n : ℝ)+1))^4 / 6 *
    Real.exp (-(2 * Real.pi * ((n : ℝ)+1) * a)) *
      (t^3 * Real.exp (-(2 * Real.pi * ((n : ℝ)+1)) * t))

theorem tailTerm_integrable (a : ℝ) (n : ℕ) :
    IntegrableOn (tailTerm a n) (Ioi 0) :=
  (SpherePacking.ForMathlib.integrableOn_pow_mul_exp_neg_mul_Ioi 3
    (b := 2 * Real.pi * ((n : ℝ)+1)) (by positivity)).const_mul _

theorem integral_tailTerm (a : ℝ) (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), tailTerm a n t) =
      Real.exp (-(2 * Real.pi * ((n : ℝ)+1) * a)) := by
  unfold tailTerm
  rw [integral_const_mul, integral_cube_exp (by positivity)]
  have h : 2 * Real.pi * ((n : ℝ)+1) ≠ 0 := by positivity
  field_simp

theorem tailTerm_nonneg (a : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    0 ≤ tailTerm a n t := by unfold tailTerm; positivity

theorem tail_integrand_eq_tsum {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    2 * t^3 / (t+a)^5 * weight (t+a) = ∑' n : ℕ, tailTerm a n t := by
  unfold weight weightSeries
  rw [← mul_assoc, ← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold tailTerm
  rw [show -(2 * Real.pi * ((n : ℝ)+1) * (t+a)) =
    -(2 * Real.pi * ((n : ℝ)+1) * a) +
      (-(2 * Real.pi * ((n : ℝ)+1)) * t) by ring, Real.exp_add]
  have hta : t + a ≠ 0 := by positivity
  field_simp
  ring

theorem summable_tail_integrals {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => ∫ t in Ioi (0 : ℝ), ‖tailTerm a n t‖) := by
  have heq (n : ℕ) : (∫ t in Ioi (0 : ℝ), ‖tailTerm a n t‖) =
      Real.exp (-(2 * Real.pi * ((n : ℝ)+1) * a)) := by
    rw [← integral_tailTerm]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact Real.norm_of_nonneg (tailTerm_nonneg a n ht)
  simp_rw [heq]
  have h := Real.summable_pow_mul_exp_neg_nat_mul 0
    (r := 2 * Real.pi * a) (by positivity)
  have h2 := (summable_nat_add_iff 1).mpr h
  refine h2.congr fun n => ?_
  simp only [pow_zero, one_mul]
  push_cast
  congr 1
  ring

/-- The cubic tail of the exact Apery weight is the full Bose kernel. -/
theorem cubic_tail_eq_bose {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), 2 * t^3 / (t+a)^5 * weight (t+a)) =
      1 / (Real.exp (2 * Real.pi * a) - 1) := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => tail_integrand_eq_tsum ha ht),
    ← integral_tsum_of_summable_integral_norm (tailTerm_integrable a)
      (summable_tail_integrals ha)]
  simp_rw [integral_tailTerm]
  have heq (n : ℕ) : Real.exp (-(2 * Real.pi * ((n : ℝ)+1) * a)) =
      Real.exp (-(2 * Real.pi * a)) * Real.exp (-(2 * Real.pi * a))^n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [tsum_congr heq, tsum_mul_left,
    tsum_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))]
  rw [Real.exp_neg]
  have he : Real.exp (2 * Real.pi * a) ≠ 0 := Real.exp_ne_zero _
  have h1 : Real.exp (2 * Real.pi * a) ≠ 1 :=
    ne_of_gt (Real.one_lt_exp_iff.mpr (by positivity))
  field_simp

/-- Full positive-translation Lévy kernel, not a Taylor truncation. -/
theorem candidateKernel_eq_weight_tail {u : ℝ} (hu : 0 < u) :
    candidateKernel u = Real.exp (3*u/2) *
      ∫ t in Ioi (0 : ℝ), 2*t^3/(t+u/Real.pi)^5 * weight (t+u/Real.pi) := by
  rw [cubic_tail_eq_bose (div_pos hu Real.pi_pos)]
  rw [show 2 * Real.pi * (u / Real.pi) = 2*u by field_simp]
  unfold candidateKernel
  have he : Real.exp (2*u) ≠ 0 := Real.exp_ne_zero _
  have h1 : Real.exp (2*u) ≠ 1 := ne_of_gt (Real.one_lt_exp_iff.mpr (by positivity))
  rw [show -2*u = -(2*u) by ring, Real.exp_neg]
  have hprod : Real.exp (-u/2) * Real.exp (2*u) = Real.exp (3*u/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← hprod]
  field_simp

end
end RHClose.Zeta5LevyKernel

#print axioms RHClose.Zeta5LevyKernel.cubic_tail_eq_bose
#print axioms RHClose.Zeta5LevyKernel.candidateKernel_eq_weight_tail
