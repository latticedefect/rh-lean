import FullConvolutionProduct

/-! Actual zeta(3) normalization of the renewal coefficients. -/
noncomputable section
open Finset ArithmeticFunction
namespace DesertTargetAudit.V295

theorem summable_cubic : Summable (fun n : ℕ => 1 / (n : ℝ)^3) :=
  Real.summable_one_div_nat_pow.mpr (by norm_num)

theorem Z3_gt_one : 1 < Z3 := by
  have hb := summable_cubic.sum_le_tsum ({1, 2} : Finset ℕ)
    (fun n _ => by positivity)
  rw [← Z3_eq_tsum] at hb
  norm_num at hb
  linarith

theorem lambda_eq : lambda = 1 / (Z3 - 1) := by
  have hz : Z3 ≠ 0 := ne_of_gt (lt_trans zero_lt_one Z3_gt_one)
  have hm : Z3 - 1 ≠ 0 := ne_of_gt (sub_pos.mpr Z3_gt_one)
  unfold lambda K a
  field_simp
  ring

theorem lambda_pos : 0 < lambda := by
  rw [lambda_eq]
  exact one_div_pos.mpr (sub_pos.mpr Z3_gt_one)

theorem cubic_tail : (∑' n : ℕ, 1 / ((n + 2 : ℕ) : ℝ)^3) = Z3 - 1 := by
  have ht := summable_cubic.sum_add_tsum_nat_add 2
  rw [← Z3_eq_tsum] at ht
  norm_num [Finset.sum_range_succ] at ht
  norm_num only [Nat.cast_add, Nat.cast_ofNat, one_div]
  linarith

theorem renewal_mass : lambda * (∑' n : ℕ, 1 / ((n + 2 : ℕ) : ℝ)^3) = 1 := by
  rw [cubic_tail, lambda_eq, one_div_mul_cancel (ne_of_gt (sub_pos.mpr Z3_gt_one))]

theorem renewal_partial_mass (N : ℕ) :
    (∑ d ∈ Icc 2 N, lambda / (d : ℝ)^3) ≤ 1 := by
  have hb := summable_cubic.sum_le_tsum (insert 1 (Icc 2 N))
    (fun n _ => by positivity)
  rw [← Z3_eq_tsum, Finset.sum_insert (by simp)] at hb
  norm_num only [Nat.cast_one, one_pow, div_one] at hb
  have hm := mul_le_mul_of_nonneg_left (show (∑ d ∈ Icc 2 N, 1 / (d : ℝ)^3) ≤ Z3 - 1 by linarith)
    (le_of_lt lambda_pos)
  have he : lambda * (Z3 - 1) = 1 := by
    rw [lambda_eq, one_div_mul_cancel (ne_of_gt (sub_pos.mpr Z3_gt_one))]
  rw [he, Finset.mul_sum] at hm
  simpa only [mul_one_div] using hm

end DesertTargetAudit.V295
