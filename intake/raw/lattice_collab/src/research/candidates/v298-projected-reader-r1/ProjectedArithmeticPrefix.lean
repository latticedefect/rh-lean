import ProjectedArithmetic
import FullConvolutionBound

/-! V298 development: exact prefix error, the complete P/h log identity, and
the every-real-height centered prefix bound. Finite estimates retain the complete
cubic tail and exact integer cutoff. Full-unit audit and acceptance remain pending.
-/
noncomputable section
open Finset ArithmeticFunction
namespace DesertTargetAudit.V298

/-- The full actual untruncated arithmetic coefficient. -/
def B : ArithmeticFunction ℝ := vonMangoldt * V295.P

/-- Separates the n=1 fractional term from the accepted absolutely convergent tail. -/
def prefixError (T : ℝ) : ℝ := -Int.fract T - V295.fractTail T

theorem prefix_P_main (T : ℝ) (hT : 0 ≤ T) :
    V295.prefixSum V295.P T = V295.a * T + prefixError T := by
  have hs := (V295.summable_fract_weight T).sum_add_tsum_nat_add 2
  norm_num [sum_range_succ] at hs
  have hs' : Int.fract T + V295.fractTail T =
      ∑' n : ℕ, (V295.muAF n / (n : ℝ)^2) * Int.fract (T / (n : ℝ)) := by
    simpa only [V295.fractTail, Nat.cast_add, Nat.cast_ofNat] using hs
  rw [V295.prefix_P_fract T hT, ← hs']
  dsimp [prefixError]
  ring

theorem prefixError_abs_le (T : ℝ) : |prefixError T| ≤ 5 / 3 := by
  calc
    |prefixError T| ≤ |Int.fract T| + |V295.fractTail T| := by
      simpa only [prefixError, abs_neg] using abs_sub (-Int.fract T) (V295.fractTail T)
    _ ≤ 1 + 2 / 3 := by
      rw [abs_of_nonneg (Int.fract_nonneg T)]
      exact add_le_add (Int.fract_lt_one T).le (V295.fractTail_abs_le T)
    _ = 5 / 3 := by norm_num

theorem B_eq_logarithmic : B = V295.D V295.P + V295.P * V295.Lr := by
  rw [B, V295.D_P]
  ring

/-- No derivative-of-cutoff term is discarded. -/
theorem full_convolution_identity (e : ℕ) :
    vonMangoldt * P_E e = V295.D (P_E e) - V295.D (h_E e) * V295.P +
      P_E e * V295.Lr := by
  rw [P_E, V295.D_mul, V295.D_P]
  ring

theorem lambda_P_E_eq_h_E_B (e : ℕ) : vonMangoldt * P_E e = h_E e * B := by
  unfold P_E B
  ring

theorem prefix_B_convolution (T : ℝ) :
    V295.prefixSum B T =
      ∑ d ∈ Icc 1 ⌊T⌋₊, vonMangoldt d * V295.prefixSum V295.P (T / d) := by
  unfold V295.prefixSum B
  rw [V295.sum_convolution]
  simp only [Nat.floor_div_natCast]

/-- The intended ordinary cubic Mangoldt moment. -/
def M3 : ℝ := ∑' n : ℕ, (vonMangoldt n : ℝ) / (n : ℝ)^3

theorem mangoldt_cubic_abs_le_square (n : ℕ) :
    |(vonMangoldt n : ℝ) / (n : ℝ)^3| ≤ 1 / (n : ℝ)^2 := by
  by_cases hn : n = 0
  · simp [hn]
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog := Real.log_le_sub_one_of_pos hn0
  have hl : (vonMangoldt n : ℝ) ≤ n := by
    have h := ArithmeticFunction.vonMangoldt_le_log (n := n)
    linarith
  rw [abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (pow_nonneg hn0.le 3))]
  calc
    _ ≤ (n : ℝ) / (n : ℝ)^3 := div_le_div_of_nonneg_right hl (pow_nonneg hn0.le 3)
    _ = 1 / (n : ℝ)^2 := by field_simp

theorem summable_mangoldt_cubic :
    Summable (fun n : ℕ => (vonMangoldt n : ℝ) / (n : ℝ)^3) :=
  V295.summable_square.of_norm_bounded (fun n => by
    simpa only [Real.norm_eq_abs] using mangoldt_cubic_abs_le_square n)

theorem M3_nonneg : 0 ≤ M3 :=
  tsum_nonneg (fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))

theorem M3_le_two : M3 ≤ 2 := by
  have ht : M3 ≤ ∑' n : ℕ, 1 / (n : ℝ)^2 := by
    exact summable_mangoldt_cubic.tsum_le_tsum
      (fun n => (le_abs_self _).trans (mangoldt_cubic_abs_le_square n)) V295.summable_square
  exact ht.trans (V295.square_tsum_le.trans (by norm_num))

def g (n : ℕ) : ℝ := B n - V295.a * (Real.log n + M3)

def G (T : ℝ) : ℝ := ∑ n ∈ Icc 1 ⌊T⌋₊, g n

theorem G_zero : G 0 = 0 := by simp [G]

/-- Centering is zero at zero, so finite Abel uses the actual arithmetic prefix. -/
def centeredP : ArithmeticFunction ℝ := V295.P - V295.scale V295.a V295.zetaAF

theorem centeredP_apply {n : ℕ} (hn : n ≠ 0) :
    centeredP n = V295.P n - V295.a := by
  change V295.P n - V295.a * V295.zetaAF n = _
  rw [V295.zetaAF_apply hn, mul_one]

theorem centeredP_prefix (N : ℕ) :
    V295.prefixSum centeredP N = prefixError N := by
  have hp := prefix_P_main (N : ℝ) (Nat.cast_nonneg N)
  have he : V295.prefixSum centeredP N = V295.prefixSum V295.P N - V295.a * N := by
    unfold V295.prefixSum
    rw [Nat.floor_natCast]
    have heq : (∑ n ∈ Icc 1 N, centeredP n) = ∑ n ∈ Icc 1 N, (V295.P n - V295.a) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact centeredP_apply (by have := (mem_Icc.mp hn).1; omega)
    rw [heq, Finset.sum_sub_distrib]
    simp [Nat.card_Icc]
    ring
  rw [he, hp]
  ring

theorem centeredP_range_abs_le (j : ℕ) : |∑ i ∈ range j, centeredP i| ≤ 5 / 3 := by
  cases j with
  | zero => norm_num
  | succ j =>
    rw [V295.range_prefix, centeredP_prefix]
    exact prefixError_abs_le _

theorem centered_log_abs_le {N : ℕ} (hN : 1 ≤ N) :
    |∑ n ∈ Icc 1 N, (V295.P n - V295.a) * Real.log n| ≤
      (10 / 3) * Real.log N := by
  have h := V295.abel_abs_le (fun n : ℕ => Real.log n) centeredP
    (m := 1) (n := N + 1) (by omega)
    (fun j _ => centeredP_range_abs_le j)
  have hlN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hv : (∑ i ∈ Ico 1 N, |Real.log (i + 1 : ℕ) - Real.log i|) = Real.log N := by
    have he : ∀ i ∈ Ico 1 N, |Real.log (i + 1 : ℕ) - Real.log i| =
        Real.log (i + 1 : ℕ) - Real.log i := by
      intro i hi
      apply abs_of_nonneg
      apply sub_nonneg.mpr
      apply Real.log_le_log
      · exact_mod_cast (by have := (mem_Ico.mp hi).1; omega : 0 < i)
      · exact_mod_cast (by omega : i ≤ i + 1)
    rw [Finset.sum_congr rfl he, Finset.sum_Ico_sub (fun i : ℕ => Real.log i) hN]
    simp
  simp only [Nat.add_sub_cancel, Nat.cast_one, Real.log_one, abs_zero,
    abs_of_nonneg hlN, add_zero, hv, Finset.Ico_add_one_right_eq_Icc] at h
  have he : (∑ n ∈ Icc 1 N, Real.log n * centeredP n) =
      ∑ n ∈ Icc 1 N, (V295.P n - V295.a) * Real.log n := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [centeredP_apply (by have := (mem_Icc.mp hn).1; omega), mul_comm]
  rw [he] at h
  nlinarith

theorem sum_range_succ_eq_Icc (f : ℕ → ℝ) (h0 : f 0 = 0) (N : ℕ) :
    (∑ n ∈ range (N + 1), f n) = ∑ n ∈ Icc 1 N, f n := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sub _ (by omega)]
  simp [h0]

theorem Lr_range_le_two (N : ℕ) : (∑ n ∈ range N, V295.Lr n) ≤ 2 := by
  cases N with
  | zero => simp
  | succ N =>
    rw [sum_range_succ_eq_Icc _ (by simp)]
    exact V295.Lr_partial_le_two N

theorem summable_Lr : Summable (fun n : ℕ => V295.Lr n) :=
  summable_of_sum_range_le V295.Lr_nonneg Lr_range_le_two

theorem Lr_tsum_le_two : (∑' n : ℕ, V295.Lr n) ≤ 2 :=
  Real.tsum_le_of_sum_range_le V295.Lr_nonneg Lr_range_le_two

def cubicPartial (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, (vonMangoldt n : ℝ) / (n : ℝ)^3

theorem cubic_tail_eq (N : ℕ) :
    M3 - cubicPartial N =
      ∑' n : ℕ, (vonMangoldt (n + (N + 1)) : ℝ) / (n + (N + 1) : ℕ)^3 := by
  have h := summable_mangoldt_cubic.sum_add_tsum_nat_add (N + 1)
  rw [sum_range_succ_eq_Icc _ (by simp)] at h
  change cubicPartial N + _ = M3 at h
  linarith

theorem cubic_tail_nonneg (N : ℕ) : 0 ≤ M3 - cubicPartial N := by
  rw [cubic_tail_eq]
  exact tsum_nonneg fun _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)

theorem Lr_tail_le_two (N : ℕ) : (∑' n : ℕ, V295.Lr (n + (N + 1))) ≤ 2 := by
  have hs := summable_Lr.sum_add_tsum_nat_add (N + 1)
  have hp : 0 ≤ ∑ n ∈ range (N + 1), V295.Lr n :=
    Finset.sum_nonneg (fun n _ => V295.Lr_nonneg n)
  linarith [Lr_tsum_le_two]

theorem summable_cubic_shift (N : ℕ) : Summable (fun n : ℕ =>
    (vonMangoldt (n + (N + 1)) : ℝ) / (n + (N + 1) : ℕ)^3) :=
  (summable_nat_add_iff (f := fun n : ℕ => (vonMangoldt n : ℝ) / (n : ℝ)^3)
    (N + 1)).mpr summable_mangoldt_cubic

theorem summable_Lr_shift (N : ℕ) : Summable (fun n : ℕ => V295.Lr (n + (N + 1))) :=
  (summable_nat_add_iff (N + 1)).mpr summable_Lr

theorem cubic_scaled_le_Lr (N n : ℕ) :
    (N : ℝ) * ((vonMangoldt (n + (N + 1)) : ℝ) / (n + (N + 1) : ℕ)^3) ≤
      V295.Lr (n + (N + 1)) := by
  let q := n + (N + 1)
  have hq : 0 < (q : ℝ) := by dsimp [q]; positivity
  have hNq : (N : ℝ) ≤ q := by
    dsimp [q]
    exact_mod_cast (by omega : N ≤ n + (N + 1))
  change (N : ℝ) * ((vonMangoldt q : ℝ) / (q : ℝ)^3) ≤ V295.Lr q
  calc
    _ ≤ (q : ℝ) * ((vonMangoldt q : ℝ) / (q : ℝ)^3) :=
      mul_le_mul_of_nonneg_right hNq (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
    _ = V295.Lr q := by rw [V295.Lr_apply]; field_simp

theorem cubic_tail_scaled_le_two (N : ℕ) : (N : ℝ) * (M3 - cubicPartial N) ≤ 2 := by
  rw [cubic_tail_eq, ← tsum_mul_left]
  exact (((summable_cubic_shift N).mul_left (N : ℝ)).tsum_le_tsum
    (cubic_scaled_le_Lr N) (summable_Lr_shift N)).trans (Lr_tail_le_two N)

theorem a_nonneg : 0 ≤ V295.a := by
  unfold V295.a
  exact div_nonneg (by norm_num) (by linarith [V295.Z3_gt_one])

theorem a_le_one : V295.a ≤ 1 := by
  unfold V295.a
  exact (div_le_one (by linarith [V295.Z3_gt_one])).mpr V295.Z3_gt_one.le

/-- The complete finite convolution at the integer cutoff. -/
theorem prefix_B_finite (N : ℕ) :
    (∑ n ∈ Icc 1 N, B n) =
      (∑ n ∈ Icc 1 N, Real.log n * V295.P n) +
      V295.a * N * cubicPartial N +
      ∑ q ∈ Icc 1 N, V295.Lr q * prefixError ((N : ℝ) / q) := by
  have hc : (∑ n ∈ Icc 1 N, (V295.Lr * V295.P) n) =
      V295.a * N * cubicPartial N +
        ∑ q ∈ Icc 1 N, V295.Lr q * prefixError ((N : ℝ) / q) := by
    rw [V295.sum_convolution]
    have he : ∀ q ∈ Icc 1 N,
        V295.Lr q * (∑ m ∈ Icc 1 (N / q), V295.P m) =
          V295.a * N * ((vonMangoldt q : ℝ) / (q : ℝ)^3) +
            V295.Lr q * prefixError ((N : ℝ) / q) := by
      intro q hq
      have hq0 : 0 < (q : ℝ) := by exact_mod_cast (mem_Icc.mp hq).1
      have hp := prefix_P_main ((N : ℝ) / q) (div_nonneg (Nat.cast_nonneg N) hq0.le)
      simp only [V295.prefixSum, Nat.floor_div_natCast, Nat.floor_natCast] at hp
      rw [hp, mul_add]
      congr 1
      rw [V295.Lr_apply]
      field_simp
    rw [Finset.sum_congr rfl he, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  rw [B_eq_logarithmic, mul_comm V295.P V295.Lr]
  simp only [ArithmeticFunction.add_apply, V295.D_apply, Finset.sum_add_distrib]
  rw [hc]
  ring

/-- No replacement of the integer cutoff by T occurs in this identity. -/
theorem G_finite_decomposition (T : ℝ) :
    G T = (∑ n ∈ Icc 1 ⌊T⌋₊, (V295.P n - V295.a) * Real.log n) +
      (∑ q ∈ Icc 1 ⌊T⌋₊, V295.Lr q * prefixError ((⌊T⌋₊ : ℝ) / q)) -
      V295.a * ⌊T⌋₊ * (M3 - cubicPartial ⌊T⌋₊) := by
  unfold G g
  simp only [mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  rw [prefix_B_finite]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp_rw [mul_comm (V295.P _) (Real.log _)]
  ring

theorem convolution_error_abs_le (N : ℕ) :
    |∑ q ∈ Icc 1 N, V295.Lr q * prefixError ((N : ℝ) / q)| ≤ 10 / 3 := by
  calc
    _ ≤ ∑ q ∈ Icc 1 N, |V295.Lr q * prefixError ((N : ℝ) / q)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Icc 1 N, V295.Lr q * (5 / 3) := by
      apply Finset.sum_le_sum
      intro q _
      rw [abs_mul, abs_of_nonneg (V295.Lr_nonneg q)]
      exact mul_le_mul_of_nonneg_left (prefixError_abs_le _) (V295.Lr_nonneg q)
    _ = (∑ q ∈ Icc 1 N, V295.Lr q) * (5 / 3) := (Finset.sum_mul ..).symm
    _ ≤ 2 * (5 / 3) := mul_le_mul_of_nonneg_right (V295.Lr_partial_le_two N) (by norm_num)
    _ = 10 / 3 := by norm_num

theorem cubic_centering_abs_le (N : ℕ) :
    |V295.a * N * (M3 - cubicPartial N)| ≤ 2 := by
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg a_nonneg (Nat.cast_nonneg N))
    (cubic_tail_nonneg N)), mul_assoc]
  calc
    _ ≤ 1 * ((N : ℝ) * (M3 - cubicPartial N)) :=
      mul_le_mul_of_nonneg_right a_le_one (mul_nonneg (Nat.cast_nonneg N) (cubic_tail_nonneg N))
    _ ≤ 2 := by simpa using cubic_tail_scaled_le_two N

/-- Literal every-real-height prefix estimate, with all finite and tail terms. -/
theorem G_abs_le {T : ℝ} (hT : 1 ≤ T) : |G T| ≤ 10 + 5 * Real.log T := by
  have hN : 1 ≤ ⌊T⌋₊ := (Nat.one_le_floor_iff T).mpr hT
  have hlog : Real.log (⌊T⌋₊ : ℝ) ≤ Real.log T :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊T⌋₊)) (Nat.floor_le (by linarith))
  have hlog0 : 0 ≤ Real.log T := Real.log_nonneg hT
  rw [G_finite_decomposition]
  calc
    _ ≤ |∑ n ∈ Icc 1 ⌊T⌋₊, (V295.P n - V295.a) * Real.log n| +
        |∑ q ∈ Icc 1 ⌊T⌋₊, V295.Lr q * prefixError ((⌊T⌋₊ : ℝ) / q)| +
        |V295.a * ⌊T⌋₊ * (M3 - cubicPartial ⌊T⌋₊)| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (10 / 3) * Real.log (⌊T⌋₊ : ℝ) + 10 / 3 + 2 :=
      add_le_add (add_le_add (centered_log_abs_le hN) (convolution_error_abs_le _))
        (cubic_centering_abs_le _)
    _ ≤ 10 + 5 * Real.log T := by nlinarith

end DesertTargetAudit.V298
