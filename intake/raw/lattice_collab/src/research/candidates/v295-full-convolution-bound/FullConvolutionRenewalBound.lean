import FullConvolutionRenewal

/-! Finite coefficient prefix estimates for the actual renewal inverse. -/
noncomputable section
open Finset ArithmeticFunction
namespace DesertTargetAudit.V295

theorem sum_divisor_reindex (N : ℕ) (w : ℕ → ℕ → ℝ) :
    (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, w d (n / d)) =
      ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d), w d m := by
  have hdset : ∀ n ∈ Icc 1 N, n.divisors = (Icc 1 N).filter (· ∣ n) := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro h
      exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega), (Nat.le_of_dvd (by omega) h.1).trans hnN⟩, h.1⟩
    · intro h
      exact ⟨h.2, by omega⟩
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ n then w d (n / d) else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hdset n hn, Finset.sum_filter]
    _ = ∑ d ∈ Icc 1 N, ∑ n ∈ Icc 1 N, if d ∣ n then w d (n / d) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
      have ht := V251.sum_filter_dvd_Icc hd0 N (fun k => (w d (k / d) : ℂ))
      have hr := congrArg Complex.re ht
      simpa [Finset.sum_filter, apply_ite, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)] using hr

theorem sum_convolution_div (f g : ArithmeticFunction ℝ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (f * g) n / (n : ℝ)) =
      ∑ d ∈ Icc 1 N, (f d / (d : ℝ)) *
        (∑ m ∈ Icc 1 (N / d), g m / (m : ℝ)) := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, (f d / (d : ℝ)) * (g (n / d) / (n / d : ℕ)) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [mul_apply_divisors, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have he : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1).symm
      rw [he]
      ring
    _ = _ := by
      rw [sum_divisor_reindex N (fun d m => (f d / (d : ℝ)) * (g m / (m : ℝ)))]
      simp only [Finset.mul_sum]

def S (N : ℕ) : ℝ := ∑ m ∈ Icc 1 N, H m / (m : ℝ)

@[simp] theorem S_zero : S 0 = 0 := by simp [S]
@[simp] theorem S_one : S 1 = 1 := by simp [S]

theorem S_nonneg (N : ℕ) : 0 ≤ S N := by
  exact Finset.sum_nonneg (fun m _ => div_nonneg (H_nonneg m) (Nat.cast_nonneg m))

theorem S_mono : Monotone S := by
  intro M N hMN
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Icc_subset_Icc (by rfl) hMN
  · intro m _ _
    exact div_nonneg (H_nonneg m) (Nat.cast_nonneg m)

theorem S_recurrence {N : ℕ} (hN : 1 ≤ N) :
    S N = 1 + ∑ d ∈ Icc 2 N, (lambda / (d : ℝ)^3) * S (N / d) := by
  have hi : Icc 1 N = insert 1 (Icc 2 N) := by ext n; simp; omega
  have hdelta : (∑ n ∈ Icc 1 N, (1 : ArithmeticFunction ℝ) n / (n : ℝ)) = 1 := by
    simp [ArithmeticFunction.one_apply, ite_div, hN]
  calc
    S N = (∑ n ∈ Icc 1 N, (1 : ArithmeticFunction ℝ) n / (n : ℝ)) +
        lambda * (∑ n ∈ Icc 1 N, (R * H) n / (n : ℝ)) := by
      unfold S
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n _
      have ht := congrArg (fun f : ArithmeticFunction ℝ => f n) H_eq_one_add
      change H n = (1 : ArithmeticFunction ℝ) n + lambda * (R * H) n at ht
      rw [ht]
      ring
    _ = 1 + lambda * ∑ d ∈ Icc 1 N, (R d / (d : ℝ)) * S (N / d) := by
      rw [hdelta, sum_convolution_div]
      rfl
    _ = _ := by
      rw [hi, Finset.sum_insert (by simp), R_one, zero_div, zero_mul, zero_add, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro d hd
      have hd1 : d ≠ 1 := by have := (Finset.mem_Icc.mp hd).1; omega
      change lambda * (((r d - (1 : ArithmeticFunction ℝ) d) / (d : ℝ)) * S (N / d)) = _
      rw [ArithmeticFunction.one_apply_ne hd1, sub_zero, r_apply]
      ring

theorem S_half_bound {N : ℕ} (hN : 1 ≤ N) : S N ≤ 1 + S (N / 2) := by
  rw [S_recurrence hN]
  apply add_le_add le_rfl
  calc
    (∑ d ∈ Icc 2 N, (lambda / (d : ℝ)^3) * S (N / d)) ≤
        ∑ d ∈ Icc 2 N, (lambda / (d : ℝ)^3) * S (N / 2) := by
      apply Finset.sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_left
      · exact S_mono (Nat.div_le_div_left (Finset.mem_Icc.mp hd).1 (by decide))
      · exact div_nonneg (le_of_lt lambda_pos) (by positivity)
    _ = (∑ d ∈ Icc 2 N, lambda / (d : ℝ)^3) * S (N / 2) := (Finset.sum_mul _ _ _).symm
    _ ≤ S (N / 2) := by
      simpa using mul_le_mul_of_nonneg_right (renewal_partial_mass N) (S_nonneg (N / 2))

theorem S_le_J (N : ℕ) : S N ≤ (J N : ℝ) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N < 2
    · interval_cases N <;> norm_num [J]
    · have hN2 : 2 ≤ N := by omega
      have hdiv : N / 2 < N := Nat.div_lt_self (by omega) (by decide)
      have hlog : 1 ≤ Nat.log 2 N := Nat.log_pos (by decide) hN2
      have he : J N = 1 + J (N / 2) := by
        simp only [J, Nat.log2_eq_log_two, Nat.log_div_base]
        omega
      rw [he, Nat.cast_add, Nat.cast_one]
      exact (S_half_bound (by omega)).trans (add_le_add le_rfl (ih (N / 2) hdiv))

theorem h_eq_square_sum {n : ℕ} (hn : n ≠ 0) :
    h n = r n * ∑ d ∈ n.divisors, muAF d * (d : ℝ)^2 := by
  rw [h, mul_apply_divisors, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 : d ≠ 0 := ne_of_gt
    (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero hn))
  have he : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1).symm
  have hdc : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
  simp only [r_apply]
  rw [he, mul_pow]
  field_simp

theorem square_sum_eq_product {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, muAF d * (d : ℝ)^2) =
      ∏ p ∈ n.primeFactors, (1 - (p : ℝ)^2) := by
  have hx := V251.sum_divisors_moebius_eq_sum_powerset hn (fun d => ((d : ℝ)^2 : ℂ))
  have hr : (∑ d ∈ n.divisors, muAF d * (d : ℝ)^2) =
      ∑ T ∈ n.primeFactors.powerset, (-1 : ℝ)^T.card * ((∏ p ∈ T, p : ℕ) : ℝ)^2 := by
    change (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * (d : ℝ)^2) = _
    exact_mod_cast hx
  have ht := Finset.prod_add (fun p : ℕ => -(p : ℝ)^2) (fun _ => (1 : ℝ)) n.primeFactors
  simp only [Finset.prod_const_one, mul_one, Finset.prod_neg] at ht
  simp only [Finset.prod_pow] at ht
  rw [hr]
  simp only [Nat.cast_prod]
  rw [ht.symm]
  apply Finset.prod_congr rfl
  intro p _
  ring

theorem h_abs_le_one (n : ℕ) : |h n| ≤ 1 := by
  by_cases hn : n = 0
  · subst n; simp
  rw [h_eq_square_sum hn, square_sum_eq_product hn, abs_mul,
    abs_of_nonneg (show 0 ≤ r n from one_div_nonneg.mpr (sq_nonneg _)), Finset.abs_prod]
  have hp : (∏ p ∈ n.primeFactors, |1 - (p : ℝ)^2|) ≤
      ∏ p ∈ n.primeFactors, (p : ℝ)^2 := by
    apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
    rw [abs_le]
    constructor <;> nlinarith
  have hprod : (∏ p ∈ n.primeFactors, (p : ℝ)) ≤ (n : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
  have hprod0 : 0 ≤ ∏ p ∈ n.primeFactors, (p : ℝ) := Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  calc
    r n * (∏ p ∈ n.primeFactors, |1 - (p : ℝ)^2|) ≤
        r n * (∏ p ∈ n.primeFactors, (p : ℝ)^2) :=
      mul_le_mul_of_nonneg_left hp (one_div_nonneg.mpr (sq_nonneg _))
    _ ≤ r n * (n : ℝ)^2 := by
      rw [Finset.prod_pow]
      apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr (sq_nonneg _))
      nlinarith
    _ = 1 := by simp [r_apply, hn0]

theorem abs_c_le_divisor_H (n : ℕ) : |c n| ≤ ∑ d ∈ n.divisors, H d := by
  rw [c_eq_h_mul_H, mul_comm h H, mul_apply_divisors]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro d _
  rw [abs_mul, abs_of_nonneg (H_nonneg d)]
  simpa using mul_le_mul_of_nonneg_left (h_abs_le_one (n / d)) (H_nonneg d)

theorem C_E_le_mul_S (N : ℕ) : C_E N ≤ (N : ℝ) * S N := by
  calc
    C_E N ≤ ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, H d :=
      Finset.sum_le_sum (fun n _ => abs_c_le_divisor_H n)
    _ = ∑ d ∈ Icc 1 N, H d * ((N / d : ℕ) : ℝ) := by
      rw [sum_divisor_reindex N (fun d _ => H d)]
      simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ d ∈ Icc 1 N, H d * ((N : ℝ) / (d : ℝ)) := by
      apply Finset.sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_left _ (H_nonneg d)
      have hdpos : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
      apply (le_div_iff₀ hdpos).mpr
      exact_mod_cast Nat.div_mul_le_self N d
    _ = (N : ℝ) * S N := by
      unfold S
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      ring

theorem C_E_le_mul_J (N : ℕ) : C_E N ≤ (N : ℝ) * (J N : ℝ) :=
  (C_E_le_mul_S N).trans (mul_le_mul_of_nonneg_left (S_le_J N) (Nat.cast_nonneg N))

end DesertTargetAudit.V295
