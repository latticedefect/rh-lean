import Mathlib

namespace DesertOctavian.V174

/-- The unquotiented odd-level convolution used by the eight-square injection. -/
def oddSplitSum (n : ℕ) : ℕ :=
  ∑ k : Fin n, (2 * k.val + 1) * (2 * (n - 1 - k.val) + 1)

theorem sum_first_odds (n : ℕ) :
    (∑ k : Fin n, (2 * k.val + 1)) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

/-- The bound carried by `Fin n` rules out truncation in the successor step. -/
theorem oddSplitSum_succ (n : ℕ) :
    oddSplitSum (n + 1) = oddSplitSum n + (2 * n ^ 2 + 2 * n + 1) := by
  have hstep (k : Fin n) : n - k.val = (n - 1 - k.val) + 1 := by
    have hk := k.isLt
    omega
  calc
    oddSplitSum (n + 1) =
        (∑ k : Fin n, (2 * k.val + 1) * (2 * (n - k.val) + 1)) +
          (2 * n + 1) := by
      simp [oddSplitSum, Fin.sum_univ_castSucc]
    _ = (∑ k : Fin n,
          ((2 * k.val + 1) * (2 * (n - 1 - k.val) + 1) +
            2 * (2 * k.val + 1))) + (2 * n + 1) := by
      congr 1
      apply Finset.sum_congr rfl
      intro k _hk
      rw [hstep k]
      ring
    _ = oddSplitSum n + (2 * n ^ 2 + 2 * n + 1) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_first_odds]
      simp only [oddSplitSum]
      ring

/-- Exact universal cubic identity, including the empty level `n = 0`. -/
theorem oddSplitSum_cubic (n : ℕ) :
    3 * oddSplitSum n = 2 * n ^ 3 + n := by
  induction n with
  | zero => simp [oddSplitSum]
  | succ n ih =>
    calc
      3 * oddSplitSum (n + 1) =
          3 * oddSplitSum n + 3 * (2 * n ^ 2 + 2 * n + 1) := by
        rw [oddSplitSum_succ]
        ring
      _ = 2 * (n + 1) ^ 3 + (n + 1) := by
        rw [ih]
        ring

end DesertOctavian.V174
