import FullConvolutionNormalization

/-! Explicit rational bounds for the actual normalizing constants. -/
noncomputable section
open Finset ArithmeticFunction
namespace DesertTargetAudit.V295

theorem summable_square : Summable (fun n : ℕ => 1 / (n : ℝ)^2) :=
  Real.summable_one_div_nat_pow.mpr (by norm_num)

theorem square_step (x : ℝ) (hx : 2 ≤ x) :
    1 / x^2 ≤ 1 / (x - 1/2) - 1 / (x + 1/2) := by
  have h0 : 0 < x := by linarith
  have hm : 0 < x - 1/2 := by linarith
  have hp : 0 < x + 1/2 := by linarith
  have hm2 : 0 < x * 2 - 1 := by linarith
  have hp2 : 0 < x * 2 + 1 := by linarith
  field_simp
  nlinarith

theorem cubic_step (x : ℝ) (hx : 2 ≤ x) :
    1 / x^3 ≤ (1/2) * (1 / (x - 1/2)^2 - 1 / (x + 1/2)^2) := by
  have h0 : 0 < x := by linarith
  have hm : 0 < x - 1/2 := by linarith
  have hp : 0 < x + 1/2 := by linarith
  have hm2 : 0 < x * 2 - 1 := by linarith
  have hp2 : 0 < x * 2 + 1 := by linarith
  field_simp
  nlinarith [sq_nonneg (x^2 - 1/4)]

theorem square_tail_le : (∑' n : ℕ, 1 / ((n + 2 : ℕ) : ℝ)^2) ≤ 2/3 := by
  apply Real.tsum_le_of_sum_range_le (fun n => by positivity)
  intro N
  have hb : (∑ n ∈ range N, 1 / ((n + 2 : ℕ) : ℝ)^2) ≤
      2/3 - 1 / ((N : ℝ) + 3/2) := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [sum_range_succ]
      have hs := square_step ((N : ℝ) + 2) (by linarith [Nat.cast_nonneg (α := ℝ) N])
      norm_num only [Nat.cast_add, Nat.cast_ofNat] at *
      have he : (N : ℝ) + 2 - 1/2 = (N : ℝ) + 3/2 := by ring
      have he' : (N : ℝ) + 2 + 1/2 = (N : ℝ) + 1 + 3/2 := by ring
      rw [he, he'] at hs
      linarith
  exact hb.trans (sub_le_self _ (by positivity))

theorem cubic_tail_le : (∑' n : ℕ, 1 / ((n + 2 : ℕ) : ℝ)^3) ≤ 2/9 := by
  apply Real.tsum_le_of_sum_range_le (fun n => by positivity)
  intro N
  have hb : (∑ n ∈ range N, 1 / ((n + 2 : ℕ) : ℝ)^3) ≤
      2/9 - (1/2) / ((N : ℝ) + 3/2)^2 := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [sum_range_succ]
      have hs := cubic_step ((N : ℝ) + 2) (by linarith [Nat.cast_nonneg (α := ℝ) N])
      norm_num only [Nat.cast_add, Nat.cast_ofNat] at *
      have he : (N : ℝ) + 2 - 1/2 = (N : ℝ) + 3/2 := by ring
      have he' : (N : ℝ) + 2 + 1/2 = (N : ℝ) + 1 + 3/2 := by ring
      rw [he, he'] at hs
      simp only [mul_sub, mul_one_div] at hs
      linarith
  exact hb.trans (sub_le_self _ (by positivity))

theorem square_tsum_le : (∑' n : ℕ, 1 / (n : ℝ)^2) ≤ 5/3 := by
  have ht := summable_square.sum_add_tsum_nat_add 2
  norm_num [sum_range_succ] at ht
  have hb := square_tail_le
  norm_num only [Nat.cast_add, Nat.cast_ofNat, one_div] at hb ⊢
  linarith

theorem Z3_le_eleven_ninths : Z3 ≤ 11/9 := by
  have hb := cubic_tail_le
  rw [cubic_tail] at hb
  linarith

theorem Z3_gt_six_fifths : 6/5 < Z3 := by
  have hb := summable_cubic.sum_le_tsum (range 17) (fun n _ => by positivity)
  rw [← Z3_eq_tsum] at hb
  norm_num [sum_range_succ] at hb
  linarith

theorem K_eq_lambda_add_one : K = lambda + 1 := by unfold lambda; ring

theorem K_bounds : 5 < K ∧ K < 6 := by
  have hz := Z3_le_eleven_ninths
  have hl := Z3_gt_six_fifths
  have hp := sub_pos.mpr Z3_gt_one
  rw [K_eq_lambda_add_one, lambda_eq]
  constructor
  · have hh : 4 * (Z3 - 1) < 1 := by linarith
    have := (lt_div_iff₀ hp).mpr hh
    linarith
  · have hh : 1 < 5 * (Z3 - 1) := by linarith
    have := (div_lt_iff₀ hp).mpr hh
    linarith

theorem lambda_lt_five : lambda < 5 := by
  have := K_bounds.2
  unfold lambda
  linarith

end DesertTargetAudit.V295
