import FullConvolutionNormalization
import FullConvolutionInverse

/-! The actual inverse coefficients as a nonnegative renewal convolution. -/
noncomputable section
open Finset ArithmeticFunction
namespace DesertTargetAudit.V295

theorem mul_scale (f g : ArithmeticFunction ℝ) (t : ℝ) :
    f * scale t g = scale t (f * g) := by
  ext n
  simp only [ArithmeticFunction.mul_apply, scale_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem scale_sub (t : ℝ) (f g : ArithmeticFunction ℝ) :
    scale t (f - g) = scale t f - scale t g := by
  ext n
  change t * (f n - g n) = t * f n - t * g n
  ring

theorem F_factorization : F = P * (1 - scale lambda R) := by
  rw [mul_sub, mul_one, mul_scale, R, mul_sub, P_mul_r, mul_one, scale_sub]
  ext n
  change K * P n - lambda * zetaAF n = P n - (lambda * zetaAF n - lambda * P n)
  dsimp [lambda]
  ring

theorem h_mul_P : h * P = 1 := by
  calc
    h * P = (muAF * zetaAF) * (r * u) := by unfold h P; ring
    _ = 1 := by rw [muAF_mul_zetaAF, r_mul_u, mul_one]

def H : ArithmeticFunction ℝ := P * c

@[simp] theorem H_one : H 1 = 1 := by simp [H]

theorem renewal_inverse : (1 - scale lambda R) * H = 1 := by
  calc
    (1 - scale lambda R) * H = F * c := by rw [F_factorization, H]; ring
    _ = 1 := F_mul_c

theorem c_eq_h_mul_H : c = h * H := by rw [H, ← mul_assoc, h_mul_P, one_mul]

theorem H_eq_one_add : H = 1 + scale lambda (R * H) := by
  have ht := renewal_inverse
  rw [sub_mul, one_mul, mul_comm (scale lambda R) H, mul_scale, mul_comm H R] at ht
  exact sub_eq_iff_eq_add.mp ht

@[simp] theorem R_one : R 1 = 0 := by
  change r 1 - (1 : ArithmeticFunction ℝ) 1 = 0
  simp

theorem R_nonneg (n : ℕ) : 0 ≤ R n := by
  by_cases hn : n = 1
  · subst n; simp
  · change 0 ≤ r n - (1 : ArithmeticFunction ℝ) n
    rw [ArithmeticFunction.one_apply_ne hn, sub_zero]
    exact one_div_nonneg.mpr (sq_nonneg _)

theorem H_recurrence (n : ℕ) :
    H n = (1 : ArithmeticFunction ℝ) n + lambda *
      ∑ d ∈ n.properDivisors, H d * R (n / d) := by
  by_cases hn : n = 0
  · subst n; simp
  have ht := congrArg (fun f : ArithmeticFunction ℝ => f n) H_eq_one_add
  simp only [ArithmeticFunction.add_apply, scale_apply] at ht
  rw [mul_comm R H, mul_apply_divisors, ← Nat.insert_self_properDivisors hn,
    Finset.sum_insert Nat.self_notMem_properDivisors] at ht
  simpa only [Nat.div_self (Nat.pos_of_ne_zero hn), R_one, mul_zero, zero_add] using ht

theorem H_nonneg (n : ℕ) : 0 ≤ H n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [H_recurrence]
    apply add_nonneg
    · by_cases hn : n = 1 <;> simp [hn]
    · apply mul_nonneg (le_of_lt lambda_pos)
      apply Finset.sum_nonneg
      intro d hd
      exact mul_nonneg (ih d (Nat.mem_properDivisors.mp hd).2) (R_nonneg _)

theorem renewal_unique (b : ArithmeticFunction ℝ)
    (hb : ∀ n, b n = (1 : ArithmeticFunction ℝ) n + lambda *
      ∑ d ∈ n.properDivisors, b d * R (n / d)) : b = H := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [hb, H_recurrence]
    congr 2
    apply Finset.sum_congr rfl
    intro d hd
    rw [ih d (Nat.mem_properDivisors.mp hd).2]

end DesertTargetAudit.V295
