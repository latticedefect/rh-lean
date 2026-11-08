import FullConvolutionConstants

/-! The actual absolutely convergent Möbius mean at three. -/
noncomputable section
open Finset ArithmeticFunction
namespace DesertTargetAudit.V295

theorem muAF_abs_le_one (n : ℕ) : |muAF n| ≤ 1 := by
  change |(ArithmeticFunction.moebius n : ℝ)| ≤ 1
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

theorem mu_div_pow_abs_le (n k : ℕ) :
    |muAF n / (n : ℝ)^k| ≤ 1 / (n : ℝ)^k := by
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)^k)]
  exact div_le_div_of_nonneg_right (muAF_abs_le_one n) (by positivity)

theorem summable_mu_cubic : Summable (fun n : ℕ => muAF n / (n : ℝ)^3) :=
  summable_cubic.of_norm_bounded (fun n => by simpa only [Real.norm_eq_abs] using mu_div_pow_abs_le n 3)

theorem summable_mu_square : Summable (fun n : ℕ => muAF n / (n : ℝ)^2) :=
  summable_square.of_norm_bounded (fun n => by simpa only [Real.norm_eq_abs] using mu_div_pow_abs_le n 2)

theorem mu_cubic_mean : (∑' n : ℕ, muAF n / (n : ℝ)^3) = a := by
  have hz : 1 < (3 : ℂ).re := by norm_num
  have ht := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hz
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hz, ← ofReal_Z3] at ht
  have he : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) 3 =
      ((∑' n : ℕ, muAF n / (n : ℝ)^3 : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    rw [LSeries.term_of_ne_zero' (by norm_num : (3 : ℂ) ≠ 0), Complex.cpow_ofNat]
    simp [muAF]
  rw [he] at ht
  have hr : Z3 * (∑' n : ℕ, muAF n / (n : ℝ)^3) = 1 := by
    exact_mod_cast ht
  unfold a
  apply (eq_div_iff (ne_of_gt (lt_trans zero_lt_one Z3_gt_one))).mpr
  nlinarith

theorem K_mul_a : K * a = lambda := by
  have hz : Z3 ≠ 0 := ne_of_gt (lt_trans zero_lt_one Z3_gt_one)
  have hm : Z3 - 1 ≠ 0 := ne_of_gt (sub_pos.mpr Z3_gt_one)
  rw [K_eq_lambda_add_one, lambda_eq]
  unfold a
  field_simp
  ring

end DesertTargetAudit.V295
