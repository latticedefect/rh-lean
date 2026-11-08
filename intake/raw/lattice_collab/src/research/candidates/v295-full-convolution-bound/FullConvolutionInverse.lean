import FullConvolutionArithmetic

/-!
Explicit recursion for the unique inverse of the actual V295 coefficient F,
followed by the paper's literal coefficient truncation. The renewal series
representation and its bounds are separate remaining obligations.
-/

noncomputable section
open Finset ArithmeticFunction

namespace DesertTargetAudit.V295

/-- A terminating triangular recursion over proper divisors. -/
def inverseCoeff (n : ℕ) : ℝ :=
  if n = 0 then 0 else if n = 1 then 1 else
    -∑ d ∈ n.properDivisors.attach, inverseCoeff d.val * F (n / d.val)
termination_by n
decreasing_by exact (Nat.mem_properDivisors.mp d.property).2

@[simp] theorem inverseCoeff_zero : inverseCoeff 0 = 0 := by
  rw [inverseCoeff]
  simp

@[simp] theorem inverseCoeff_one : inverseCoeff 1 = 1 := by
  rw [inverseCoeff]
  simp

def c : ArithmeticFunction ℝ := ⟨inverseCoeff, inverseCoeff_zero⟩

@[simp] theorem c_one : c 1 = 1 := inverseCoeff_one

theorem c_recurrence {n : ℕ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) :
    c n = -∑ d ∈ n.properDivisors, c d * F (n / d) := by
  change inverseCoeff n = -∑ d ∈ n.properDivisors, inverseCoeff d * F (n / d)
  rw [inverseCoeff, if_neg hn0, if_neg hn1]
  exact congrArg (fun x : ℝ => -x)
    (Finset.sum_attach n.properDivisors (fun d : ℕ => inverseCoeff d * F (n / d)))

/-- Ordered divisor-pair convolution written with the first divisor free. -/
theorem mul_apply_divisors (f g : ArithmeticFunction ℝ) (n : ℕ) :
    (f * g) n = ∑ d ∈ n.divisors, f d * g (n / d) := by
  rw [ArithmeticFunction.mul_apply, ← Nat.map_div_right_divisors, Finset.sum_map]
  rfl

theorem c_mul_F : c * F = 1 := by
  ext n
  by_cases hn0 : n = 0
  · subst n; simp
  by_cases hn1 : n = 1
  · subst n; simp
  rw [mul_apply_divisors, ← Nat.insert_self_properDivisors hn0,
    Finset.sum_insert Nat.self_notMem_properDivisors]
  simp only [Nat.div_self (Nat.pos_of_ne_zero hn0), F_one, mul_one,
    c_recurrence hn0 hn1, ArithmeticFunction.one_apply_ne hn1]
  ring

theorem F_mul_c : F * c = 1 := by rw [mul_comm, c_mul_F]

theorem inverse_unique (b : ArithmeticFunction ℝ) (hb : b * F = 1) : b = c := by
  calc
    b = b * 1 := (mul_one b).symm
    _ = b * (F * c) := by rw [F_mul_c]
    _ = (b * F) * c := (mul_assoc b F c).symm
    _ = c := by rw [hb, one_mul]

/-- Exactly the original sharp coefficient cutoff. -/
def c_E (E : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ E then c n else 0, by simp⟩

def F_E (E : ℕ) : ArithmeticFunction ℝ := c_E E * F
def G_E (E : ℕ) : ArithmeticFunction ℝ := c_E E * zetaAF
def C_E (E : ℕ) : ℝ := ∑ d ∈ Icc 1 E, |c d|
def J (E : ℕ) : ℕ := 1 + Nat.log2 E

theorem c_E_apply (E n : ℕ) : c_E E n = if n ≤ E then c n else 0 := rfl

theorem F_E_eq_inverse_product {E n : ℕ} (hn : n ≤ E) :
    F_E E n = (c * F) n := by
  simp only [F_E, ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro p hp
  have hpE : p.1 ≤ E :=
    (Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hp)).trans hn
  simp [c_E_apply, hpE]

theorem F_E_eq_delta {E n : ℕ} (hn : n ≤ E) :
    F_E E n = (1 : ArithmeticFunction ℝ) n := by
  rw [F_E_eq_inverse_product hn, c_mul_F]

theorem F_E_one {E : ℕ} (hE : 1 ≤ E) : F_E E 1 = 1 := by
  rw [F_E_eq_delta hE, ArithmeticFunction.one_one]

theorem F_E_zero_range {E n : ℕ} (hn2 : 2 ≤ n) (hnE : n ≤ E) : F_E E n = 0 := by
  rw [F_E_eq_delta hnE, ArithmeticFunction.one_apply_ne (by omega)]

end DesertTargetAudit.V295
