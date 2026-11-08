import FullConvolutionRenewalBound

/-! V298 source-only: the actual h/P sharp cutoff, distinct from V295 c/F. -/
noncomputable section
open Finset ArithmeticFunction
namespace DesertTargetAudit.V298

def h_E (E : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ E then V295.h n else 0, by simp⟩

def P_E (E : ℕ) : ArithmeticFunction ℝ := h_E E * V295.P

theorem h_E_apply (E n : ℕ) : h_E E n = if n ≤ E then V295.h n else 0 := rfl

theorem h_E_abs_le_one (E n : ℕ) : |h_E E n| ≤ 1 := by
  by_cases hn : n ≤ E
  · simpa [h_E_apply, hn] using V295.h_abs_le_one n
  · simp [h_E_apply, hn]

theorem P_E_eq_inverse_product {E n : ℕ} (hn : n ≤ E) :
    P_E E n = (V295.h * V295.P) n := by
  simp only [P_E, ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro p hp
  have hpE : p.1 ≤ E :=
    (Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hp)).trans hn
  simp [h_E_apply, hpE]

theorem P_E_eq_delta {E n : ℕ} (hn : n ≤ E) :
    P_E E n = (1 : ArithmeticFunction ℝ) n := by
  rw [P_E_eq_inverse_product hn, V295.h_mul_P]

theorem P_E_one {E : ℕ} (hE : 1 ≤ E) : P_E E 1 = 1 := by
  rw [P_E_eq_delta hE, ArithmeticFunction.one_one]

theorem P_E_zero_range {E n : ℕ} (hn2 : 2 ≤ n) (hnE : n ≤ E) :
    P_E E n = 0 := by
  rw [P_E_eq_delta hnE, ArithmeticFunction.one_apply_ne (by omega)]

/-- All coefficients are retained beyond the cutoff. -/
def tail_E (e : ℕ) : ArithmeticFunction ℝ := P_E e - 1

theorem tail_E_zero_of_le {e n : ℕ} (hn : n ≤ e) : tail_E e n = 0 := by
  change P_E e n - (1 : ArithmeticFunction ℝ) n = 0
  rw [P_E_eq_delta hn, sub_self]

theorem tail_E_eq_of_gt {e n : ℕ} (he : 1 ≤ e) (hn : e < n) :
    tail_E e n = P_E e n := by
  change P_E e n - (1 : ArithmeticFunction ℝ) n = P_E e n
  rw [ArithmeticFunction.one_apply_ne (by omega), sub_zero]

theorem convolution_split (e : ℕ) :
    vonMangoldt * P_E e = vonMangoldt + vonMangoldt * tail_E e := by
  unfold tail_E
  ring

end DesertTargetAudit.V298
