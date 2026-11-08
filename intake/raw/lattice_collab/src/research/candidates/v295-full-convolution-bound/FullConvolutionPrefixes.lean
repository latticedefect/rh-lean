import FullConvolutionMean
import FullConvolutionRenewalBound

/-! Exact fractional-part identity and uniform actual signed prefixes. -/
noncomputable section
open Finset ArithmeticFunction
namespace DesertTargetAudit.V295

def prefixSum (f : ArithmeticFunction ℝ) (T : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊T⌋₊, f n

def fractTail (T : ℝ) : ℝ :=
  ∑' n : ℕ, (muAF (n + 2) / ((n + 2 : ℕ) : ℝ)^2) *
    Int.fract (T / ((n + 2 : ℕ) : ℝ))

theorem fract_weight_abs_le (T : ℝ) (n : ℕ) :
    |(muAF n / (n : ℝ)^2) * Int.fract (T / (n : ℝ))| ≤ 1 / (n : ℝ)^2 := by
  rw [abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
  calc
    |muAF n / (n : ℝ)^2| * Int.fract (T / (n : ℝ)) ≤
        (1 / (n : ℝ)^2) * 1 :=
      mul_le_mul (mu_div_pow_abs_le n 2) (le_of_lt (Int.fract_lt_one _))
        (Int.fract_nonneg _) (by positivity)
    _ = _ := mul_one _

theorem summable_fract_weight (T : ℝ) :
    Summable (fun n : ℕ => (muAF n / (n : ℝ)^2) * Int.fract (T / (n : ℝ))) :=
  summable_square.of_norm_bounded (fun n => by
    simpa only [Real.norm_eq_abs] using fract_weight_abs_le T n)

theorem fractTail_abs_le (T : ℝ) : |fractTail T| ≤ 2/3 := by
  have hs : Summable (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ)^2) :=
    (summable_nat_add_iff 2).mpr summable_square
  have hb := tsum_of_norm_bounded (f := fun n : ℕ => (muAF (n + 2) / ((n + 2 : ℕ) : ℝ)^2) * Int.fract (T / ((n + 2 : ℕ) : ℝ))) hs.hasSum (fun n => by
    simpa only [Real.norm_eq_abs] using fract_weight_abs_le T (n + 2))
  exact (show |fractTail T| ≤ ∑' n : ℕ, 1 / ((n + 2 : ℕ) : ℝ)^2 from hb).trans square_tail_le

theorem nat_floor_eq_sub_fract {x : ℝ} (hx : 0 ≤ x) :
    (⌊x⌋₊ : ℝ) = x - Int.fract x := by
  rw [natCast_floor_eq_intCast_floor hx]
  linarith [Int.floor_add_fract x]

theorem prefix_P_floor (T : ℝ) :
    prefixSum P T = ∑ d ∈ Icc 1 ⌊T⌋₊, (muAF d / (d : ℝ)^2) * (⌊T / (d : ℝ)⌋₊ : ℝ) := by
  unfold prefixSum
  simp_rw [P_eq_divisor_sum]
  rw [sum_divisor_reindex ⌊T⌋₊ (fun d _ => muAF d * r d)]
  apply Finset.sum_congr rfl
  intro d _
  rw [Nat.floor_div_natCast]
  simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, r_apply]
  ring

theorem floor_weight_zero_outside (T : ℝ) (n : ℕ) (hn : n ∉ Icc 1 ⌊T⌋₊) :
    (muAF n / (n : ℝ)^2) * (⌊T / (n : ℝ)⌋₊ : ℝ) = 0 := by
  by_cases hn0 : n = 0
  · subst n; simp
  have hN : ⌊T⌋₊ < n := by simp only [mem_Icc] at hn; omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have ht : T < (n : ℝ) := Nat.lt_of_floor_lt hN
  have hf : ⌊T / (n : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr ((div_lt_one hnpos).mpr ht)
  simp [hf]

theorem floor_weight_eq (T : ℝ) (hT : 0 ≤ T) (n : ℕ) :
    (muAF n / (n : ℝ)^2) * (⌊T / (n : ℝ)⌋₊ : ℝ) =
      T * (muAF n / (n : ℝ)^3) -
        (muAF n / (n : ℝ)^2) * Int.fract (T / (n : ℝ)) := by
  rw [nat_floor_eq_sub_fract (div_nonneg hT (Nat.cast_nonneg n))]
  ring

theorem prefix_P_fract (T : ℝ) (hT : 0 ≤ T) :
    prefixSum P T = T * a -
      ∑' n : ℕ, (muAF n / (n : ℝ)^2) * Int.fract (T / (n : ℝ)) := by
  rw [prefix_P_floor]
  calc
    _ = ∑' n : ℕ, (muAF n / (n : ℝ)^2) * (⌊T / (n : ℝ)⌋₊ : ℝ) :=
      (tsum_eq_sum (s := Icc 1 ⌊T⌋₊) (floor_weight_zero_outside T)).symm
    _ = ∑' n : ℕ, (T * (muAF n / (n : ℝ)^3) -
        (muAF n / (n : ℝ)^2) * Int.fract (T / (n : ℝ))) :=
      tsum_congr (floor_weight_eq T hT)
    _ = _ := by
      rw [Summable.tsum_sub (summable_mu_cubic.mul_left T) (summable_fract_weight T),
        tsum_mul_left, mu_cubic_mean]

theorem prefix_F_linear (T : ℝ) :
    prefixSum F T = K * prefixSum P T - lambda * (⌊T⌋₊ : ℝ) := by
  unfold prefixSum
  have hz : (∑ n ∈ Icc 1 ⌊T⌋₊, zetaAF n) = (⌊T⌋₊ : ℝ) := by
    calc
      _ = ∑ n ∈ Icc 1 ⌊T⌋₊, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro n hn
        exact zetaAF_apply (by have := (Finset.mem_Icc.mp hn).1; omega)
      _ = _ := by simp [Nat.card_Icc]
  rw [← hz, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rfl

theorem prefix_F_fract (T : ℝ) (hT : 0 ≤ T) :
    prefixSum F T = -Int.fract T - K * fractTail T := by
  have hs := (summable_fract_weight T).sum_add_tsum_nat_add 2
  norm_num [sum_range_succ] at hs
  have hs' : Int.fract T + fractTail T =
      ∑' n : ℕ, (muAF n / (n : ℝ)^2) * Int.fract (T / (n : ℝ)) := by
    simpa only [fractTail, Nat.cast_add, Nat.cast_ofNat] using hs
  rw [prefix_F_linear, prefix_P_fract T hT, nat_floor_eq_sub_fract hT, ← hs']
  have hk := K_mul_a
  have hl : lambda = K - 1 := rfl
  linear_combination T * hk + Int.fract T * hl

theorem prefix_F_abs_le (T : ℝ) (hT : 0 ≤ T) : |prefixSum F T| ≤ 5 := by
  rw [prefix_F_fract T hT]
  have hk : 0 ≤ K := le_of_lt (lt_trans (by norm_num) K_bounds.1)
  calc
    |-Int.fract T - K * fractTail T| ≤ |Int.fract T| + |K * fractTail T| := by
      simpa only [abs_neg] using abs_sub (-Int.fract T) (K * fractTail T)
    _ = Int.fract T + K * |fractTail T| := by
      rw [abs_of_nonneg (Int.fract_nonneg T), abs_mul, abs_of_nonneg hk]
    _ ≤ 1 + K * (2/3) :=
      add_le_add (le_of_lt (Int.fract_lt_one T)) (mul_le_mul_of_nonneg_left (fractTail_abs_le T) hk)
    _ ≤ 5 := by linarith [K_bounds.2]

theorem sum_convolution (f g : ArithmeticFunction ℝ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (f * g) n) =
      ∑ d ∈ Icc 1 N, f d * (∑ m ∈ Icc 1 (N / d), g m) := by
  simp_rw [mul_apply_divisors]
  rw [sum_divisor_reindex N (fun d m => f d * g m)]
  simp only [Finset.mul_sum]

theorem prefix_F_E_convolution (E : ℕ) (Y : ℝ) :
    prefixSum (F_E E) Y = ∑ d ∈ Icc 1 ⌊Y⌋₊, c_E E d * prefixSum F (Y / (d : ℝ)) := by
  unfold prefixSum F_E
  rw [sum_convolution]
  simp only [Nat.floor_div_natCast]

theorem prefix_F_E_abs_le (E : ℕ) (Y : ℝ) (hY : 0 ≤ Y) :
    |prefixSum (F_E E) Y| ≤ 5 * C_E E := by
  rw [prefix_F_E_convolution]
  calc
    _ ≤ ∑ d ∈ Icc 1 ⌊Y⌋₊, |c_E E d * prefixSum F (Y / (d : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Icc 1 ⌊Y⌋₊, |c_E E d| * 5 := by
      apply Finset.sum_le_sum
      intro d _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (prefix_F_abs_le _ (div_nonneg hY (Nat.cast_nonneg d))) (abs_nonneg _)
    _ = 5 * ∑ d ∈ Icc 1 ⌊Y⌋₊, |c_E E d| := by rw [Finset.mul_sum]; congr 1; ext d; ring
    _ ≤ 5 * C_E E := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold C_E
      calc
        (∑ d ∈ Icc 1 ⌊Y⌋₊, |c_E E d|) = ∑ d ∈ Icc 1 (min ⌊Y⌋₊ E), |c d| := by
          simp only [c_E_apply, apply_ite, abs_zero, ← Finset.sum_filter]
          congr 1
          ext d
          simp only [mem_filter, mem_Icc, le_min_iff]
          tauto
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc (by rfl) (min_le_right _ _)) (fun d _ _ => abs_nonneg _)

end DesertTargetAudit.V295
