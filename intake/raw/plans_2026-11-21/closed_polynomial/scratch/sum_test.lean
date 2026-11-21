import Mathlib

def chooseF (n k : ℕ) : ℕ := if k ≤ n then n.factorial / (k.factorial * (n - k).factorial) else 0

def triF (a b : ℤ) (m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (m + 1), (if j ≤ 2 * m then (if (2 * m - j) % 2 = 0 then
    a ^ (j - (2 * m - j) / 2) * (chooseF j ((2 * m - j) / 2) : ℤ) else 0) else 0) * (b ^ (m - j) * (chooseF m j : ℤ))

example : triF (-35) (-98) 146 % 293 = 0 := by decide +kernel
example : triF (-35) (-98) 140 % 281 ≠ 0 := by decide +kernel
example : triF (-1) 0 140 % 281 ≠ 0 := by decide +kernel
example : triF (-1) 0 141 % 283 = 0 := by decide +kernel
