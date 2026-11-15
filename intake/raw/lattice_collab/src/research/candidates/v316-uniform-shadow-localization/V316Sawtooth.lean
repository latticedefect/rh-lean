import Mathlib

/-!
V316 generic finite helpers (scope T1): the centered discrete sawtooth and an
explicit finite Abel summation identity on a natural interval. No project object
is used here; the V298/V313 instantiation is in `V316Shadow`.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace DesertTargetAudit.V316

/-- Centered discrete sawtooth
`s_q(n) = ((n / q : ℕ) : ℝ) - n / q + (q - 1 : ℕ) / (2 q)`, with natural division
and natural subtraction exactly as in the scope. -/
def sawtooth (q n : ℕ) : ℝ :=
  ((n / q : ℕ) : ℝ) - (n : ℝ) / (q : ℝ) + ((q - 1 : ℕ) : ℝ) / (2 * (q : ℝ))

/-- Closed form through the natural remainder, for `q ≥ 1`. -/
theorem sawtooth_eq_mod {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    sawtooth q n = (((q - 1 : ℕ) : ℝ) - 2 * ((n % q : ℕ) : ℝ)) / (2 * (q : ℝ)) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hdecomp : (n : ℝ) = (q : ℝ) * ((n / q : ℕ) : ℝ) + ((n % q : ℕ) : ℝ) := by
    have h := Nat.div_add_mod n q
    exact_mod_cast h.symm
  unfold sawtooth
  rw [hdecomp]
  field_simp
  ring

/-- `|s_q(n)| ≤ (q - 1) / (2 q)` for every natural `n` and `q ≥ 1`. -/
theorem sawtooth_abs_le {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    |sawtooth q n| ≤ ((q - 1 : ℕ) : ℝ) / (2 * (q : ℝ)) := by
  have hq0 : (0 : ℝ) < 2 * (q : ℝ) := by
    have : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    linarith
  have hr : ((n % q : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show n % q ≤ q - 1 by have := Nat.mod_lt n (show 0 < q by omega); omega)
  have hr0 : (0 : ℝ) ≤ ((n % q : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [sawtooth_eq_mod hq n, abs_div, abs_of_pos hq0]
  apply div_le_div_of_nonneg_right _ hq0.le
  rw [abs_le]
  constructor <;> linarith

/-- The sawtooth bound written as `(1 - 1/q) / 2`. -/
theorem two_mul_sawtooth_bound {q : ℕ} (hq : 1 ≤ q) :
    2 * (((q - 1 : ℕ) : ℝ) / (2 * (q : ℝ))) = 1 - 1 / (q : ℝ) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  rw [Nat.cast_sub hq, Nat.cast_one]
  field_simp

/-- Successor increment `s_q(n+1) - s_q(n) = 1_{q ∣ n+1} - 1/q`. -/
theorem sawtooth_succ_sub {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    sawtooth q (n + 1) - sawtooth q n =
      (if q ∣ n + 1 then (1 : ℝ) else 0) - 1 / (q : ℝ) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  unfold sawtooth
  rw [Nat.succ_div]
  by_cases h : q ∣ n + 1
  · simp only [if_pos h]
    push_cast
    field_simp
    ring
  · simp only [if_neg h]
    push_cast
    field_simp
    ring

/-- Predecessor increment `s_q(n) - s_q(n-1) = 1_{q ∣ n} - 1/q`, asserted only for `n ≥ 1`. -/
theorem sawtooth_sub_pred {q : ℕ} (hq : 1 ≤ q) {n : ℕ} (hn : 1 ≤ n) :
    sawtooth q n - sawtooth q (n - 1) =
      (if q ∣ n then (1 : ℝ) else 0) - 1 / (q : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact sawtooth_succ_sub hq m

/-- Finite Abel summation on `Icc L R` with both boundary terms. -/
theorem abel_Icc (s a : ℕ → ℝ) {L R : ℕ} (hLR : L ≤ R) :
    ∑ n ∈ Finset.Icc L R, (s n - s (n - 1)) * a n =
      s R * a R - s (L - 1) * a L + ∑ n ∈ Finset.Ico L R, s n * (a n - a (n + 1)) := by
  induction R, hLR using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty,
      add_zero]
    ring
  | succ R hLR ih =>
    rw [Finset.sum_Icc_succ_top (by omega : L ≤ R + 1), ih, Finset.sum_Ico_succ_top hLR,
      Nat.add_sub_cancel]
    ring

end DesertTargetAudit.V316
