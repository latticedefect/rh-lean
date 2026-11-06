import RiemannHypothesis.ArchKernel
import Mathlib.NumberTheory.ZetaValues

open Complex RiemannHypothesis

namespace Num45

/-- the shifted point `w + 1`, `w = 1/4 + (45/2) i` -/
private lemma w1_re : (0 : ℝ) < ((1 / 4 + ((45 : ℝ) : ℂ) / 2 * I) + 1).re := by simp; norm_num

/-- each real term of the shifted digamma series -/
private lemma term_re (n : ℕ) :
    ((((n : ℂ) + 1)⁻¹ - ((1 / 4 + ((45 : ℝ) : ℂ) / 2 * I) + 1 + n)⁻¹)).re
      = 1 / ((n : ℝ) + 1) - ((n : ℝ) + 5 / 4) / (((n : ℝ) + 5 / 4) ^ 2 + (45 / 2) ^ 2) := by
  rw [Complex.sub_re, Complex.inv_re, Complex.inv_re, Complex.normSq_apply, Complex.normSq_apply]
  simp
  ring_nf

private lemma term_nonneg (n : ℕ) :
    0 ≤ 1 / ((n : ℝ) + 1) - ((n : ℝ) + 5 / 4) / (((n : ℝ) + 5 / 4) ^ 2 + (45 / 2) ^ 2) := by
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < ((n : ℝ) + 5 / 4) ^ 2 + (45 / 2) ^ 2 := by positivity
  rw [sub_nonneg, div_le_div_iff₀ h2 h1]
  nlinarith [sq_nonneg ((n : ℝ) + 5 / 4)]

/-- the digamma tail is summable to the right of `Re z = 1/4` (`‖·‖ ≤ 4‖z − 1‖/(n+1)²`) -/
private lemma tail_summable' (z : ℂ) (hzre : 1 / 4 ≤ z.re) :
    Summable (fun n : ℕ => ((n : ℂ) + 1)⁻¹ - (z + n)⁻¹) := by
  have hbase : Summable (fun n : ℕ => ‖z - 1‖ * (4 / ((n : ℝ) + 1) ^ 2)) := by
    apply Summable.mul_left
    have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have h2 := (summable_nat_add_iff 1).mpr h
    push_cast at h2
    simpa [div_eq_mul_inv] using h2.mul_left (4 : ℝ)
  apply Summable.of_norm_bounded hbase
  intro n
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hzn : z.re + (n : ℝ) ≤ ‖z + (n : ℂ)‖ := by
    have := Complex.re_le_norm (z + (n : ℂ))
    simp only [Complex.add_re, Complex.natCast_re] at this; linarith
  have hne1 : ((n : ℂ) + 1) ≠ 0 := by
    intro h; have : ((n : ℂ) + 1).re = 0 := by rw [h]; simp
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at this; linarith
  have hne2 : z + (n : ℂ) ≠ 0 := by
    intro h; have : (z + (n : ℂ)).re = 0 := by rw [h]; simp
    simp only [Complex.add_re, Complex.natCast_re] at this; linarith
  have hid : ((n : ℂ) + 1)⁻¹ - (z + n)⁻¹ = (z - 1) / (((n : ℂ) + 1) * (z + n)) := by
    field_simp; ring
  rw [hid, norm_div, norm_mul]
  have hden1 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
    rw [show ((n : ℂ) + 1) = ((((n : ℝ) + 1 : ℝ)) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hlow : ((n : ℝ) + 1) / 4 ≤ ‖z + (n : ℂ)‖ := by linarith
  rw [hden1]
  calc ‖z - 1‖ / (((n : ℝ) + 1) * ‖z + (n : ℂ)‖)
      ≤ ‖z - 1‖ / (((n : ℝ) + 1) * (((n : ℝ) + 1) / 4)) := by
        apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hlow (by positivity)
    _ = ‖z - 1‖ * (4 / ((n : ℝ) + 1) ^ 2) := by field_simp

private lemma summable_terms :
    Summable (fun n : ℕ => (((n : ℂ) + 1)⁻¹ - ((1 / 4 + ((45 : ℝ) : ℂ) / 2 * I) + 1 + n)⁻¹)) :=
  tail_summable' _ (by simp)

private lemma partial_sum :
    (3.29 : ℝ) < ∑ n ∈ Finset.range 20,
      (1 / ((n : ℝ) + 1) - ((n : ℝ) + 5 / 4) / (((n : ℝ) + 5 / 4) ^ 2 + (45 / 2) ^ 2)) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem archKernel_45_gt : Real.sqrt 2 * Real.log 2 + 1 / 4 < archKernel 45 := by
  set w : ℂ := 1 / 4 + ((45 : ℝ) : ℂ) / 2 * I with hw
  have hs : ∀ m : ℕ, w ≠ -(m : ℂ) := by
    intro m h
    have := congrArg Complex.im h
    simp [hw] at this
  have hrec := Complex.digamma_apply_add_one w hs
  have hser := RiemannHypothesis.ArchKernel.digamma_eq_neg_gamma_add_tail_series w1_re
  have hdig : Complex.digamma w = Complex.digamma (w + 1) - w⁻¹ := by rw [hrec]; ring
  have hre : (Complex.digamma w).re
      = -Real.eulerMascheroniConstant
        + ∑' n : ℕ, (1 / ((n : ℝ) + 1) - ((n : ℝ) + 5 / 4) / (((n : ℝ) + 5 / 4) ^ 2 + (45 / 2) ^ 2))
        - (1 / 4) / ((1 / 4) ^ 2 + (45 / 2) ^ 2) := by
    rw [hdig, hser, Complex.sub_re, Complex.add_re, Complex.re_tsum summable_terms]
    simp only [term_re]
    rw [Complex.inv_re, Complex.normSq_apply]
    simp [hw]
    norm_num
  have hsumR : Summable (fun n : ℕ =>
      (1 / ((n : ℝ) + 1) - ((n : ℝ) + 5 / 4) / (((n : ℝ) + 5 / 4) ^ 2 + (45 / 2) ^ 2))) := by
    refine (Complex.reCLM.summable summable_terms).congr (fun n => ?_)
    rw [Complex.reCLM_apply]; exact term_re n
  have hpart := hsumR.sum_le_tsum (Finset.range 20) (fun n _ => term_nonneg n)
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hpi : Real.log Real.pi < 2 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    exact Real.log_lt_log Real.pi_pos (by norm_num; linarith [Real.pi_lt_four])
  have hl2 := Real.log_two_lt_d9
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsq : Real.sqrt 2 < 1.4143 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hps := partial_sum
  unfold archKernel
  rw [show ((45 : ℝ) : ℂ) = ((45 : ℝ) : ℂ) from rfl, ← hw, hre]
  nlinarith [mul_lt_mul_of_pos_right hsq hl2p]

/-- termwise upper bound: `t_n ≤ ((45/2)² + 1)/(n+1)²` -/
private lemma term_le (n : ℕ) :
    1 / ((n : ℝ) + 1) - ((n : ℝ) + 5 / 4) / (((n : ℝ) + 5 / 4) ^ 2 + (45 / 2) ^ 2)
      ≤ ((45 / 2) ^ 2 + 1) * (1 / ((n : ℝ) + 1) ^ 2) := by
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < ((n : ℝ) + 5 / 4) ^ 2 + (45 / 2) ^ 2 := by positivity
  rw [div_sub_div _ _ h1.ne' h2.ne', mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith [sq_nonneg ((n : ℝ) + 1), mul_nonneg hn (sq_nonneg (n : ℝ)), mul_nonneg hn hn,
    mul_nonneg (mul_nonneg hn hn) (sq_nonneg (n : ℝ))]

private lemma re_digamma_45 :
    (Complex.digamma (1 / 4 + ((45 : ℝ) : ℂ) / 2 * I)).re
      = -Real.eulerMascheroniConstant
        + ∑' n : ℕ, (1 / ((n : ℝ) + 1) - ((n : ℝ) + 5 / 4) / (((n : ℝ) + 5 / 4) ^ 2 + (45 / 2) ^ 2))
        - (1 / 4) / ((1 / 4) ^ 2 + (45 / 2) ^ 2) := by
  set w : ℂ := 1 / 4 + ((45 : ℝ) : ℂ) / 2 * I with hw
  have hs : ∀ m : ℕ, w ≠ -(m : ℂ) := by
    intro m h
    have := congrArg Complex.im h
    simp [hw] at this
  have hrec := Complex.digamma_apply_add_one w hs
  have hser := RiemannHypothesis.ArchKernel.digamma_eq_neg_gamma_add_tail_series w1_re
  have hdig : Complex.digamma w = Complex.digamma (w + 1) - w⁻¹ := by rw [hrec]; ring
  rw [hdig, hser, Complex.sub_re, Complex.add_re, Complex.re_tsum summable_terms]
  simp only [term_re]
  rw [Complex.inv_re, Complex.normSq_apply]
  simp [hw]
  norm_num

theorem archKernel_45_le : archKernel 45 ≤ 900 := by
  have hsumR : Summable (fun n : ℕ =>
      (1 / ((n : ℝ) + 1) - ((n : ℝ) + 5 / 4) / (((n : ℝ) + 5 / 4) ^ 2 + (45 / 2) ^ 2))) := by
    refine (Complex.reCLM.summable summable_terms).congr (fun n => ?_)
    rw [Complex.reCLM_apply]; exact term_re n
  have hz : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using h
  have hle : ∑' n : ℕ, (1 / ((n : ℝ) + 1) - ((n : ℝ) + 5 / 4) / (((n : ℝ) + 5 / 4) ^ 2 + (45 / 2) ^ 2))
      ≤ ((45 / 2) ^ 2 + 1) * (Real.pi ^ 2 / 6) := by
    rw [← (hz.mul_left ((45 / 2) ^ 2 + 1)).tsum_eq]
    exact hsumR.tsum_le_tsum term_le (hz.summable.mul_left _)
  have hγ := Real.one_half_lt_eulerMascheroniConstant
  have hlp : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hpi := Real.pi_lt_d2
  unfold archKernel
  rw [re_digamma_45]
  have hsmall : (0 : ℝ) ≤ (1 / 4) / ((1 / 4) ^ 2 + (45 / 2) ^ 2) := by positivity
  nlinarith [Real.pi_pos]

theorem archKernel_zero_ge : -7 ≤ archKernel 0 := by
  set w : ℂ := 1 / 4 + (((0 : ℝ) : ℂ)) / 2 * I with hw
  have hw' : w = 1 / 4 := by simp [hw]
  have hs : ∀ m : ℕ, w ≠ -(m : ℂ) := by
    intro m h
    have := congrArg Complex.re h
    rw [hw'] at this; simp at this
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
  have hrec := Complex.digamma_apply_add_one w hs
  have h1 : (0 : ℝ) < (w + 1).re := by rw [hw']; norm_num
  have hser := RiemannHypothesis.ArchKernel.digamma_eq_neg_gamma_add_tail_series h1
  have hsum := tail_summable' (w + 1) (by rw [hw']; norm_num)
  have hdig : Complex.digamma w = Complex.digamma (w + 1) - w⁻¹ := by rw [hrec]; ring
  have hnn : 0 ≤ (∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (w + 1 + n)⁻¹)).re := by
    rw [Complex.re_tsum hsum]
    refine tsum_nonneg (fun n => ?_)
    rw [hw', Complex.sub_re, Complex.inv_re, Complex.inv_re, Complex.normSq_apply,
      Complex.normSq_apply]
    simp
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < 1 / 4 + 1 + (n : ℝ) := by positivity
    exact inv_anti₀ h1 (by linarith)
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hpi : Real.log Real.pi < 2 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    exact Real.log_lt_log Real.pi_pos (by norm_num; linarith [Real.pi_lt_four])
  have hl2 := Real.log_two_lt_d9
  have hwinv : (w⁻¹).re = 4 := by rw [hw']; norm_num
  unfold archKernel
  rw [← hw, hdig, hser, Complex.sub_re, Complex.add_re, hwinv]
  simp only [Complex.neg_re, Complex.ofReal_re]
  linarith

end Num45
