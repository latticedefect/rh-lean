-- MOVED from intake/raw/plans_2026-11-22/hecke_touch/scratch/EvenFour.lean@3844aae6e (whole file, raw; scratch-only result).
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity

/-! Quick test: the even case from odd Goldbach. `IsSumOfThreePrimes`, `IsSumOfTwoPrimes`, `Statement` and
`TernaryGoldbachFrom` are copied word for word from calr3/ternary-goldbach `TernaryGoldbach/Statement.lean`, whose
`ternary_goldbach_of_hypotheses : PlattGRH → BinaryGoldbachInput → Statement` and
`ternary_goldbach_large_of_hypotheses : PlattGRH → TernaryGoldbachFrom (10 ^ 27)` take `PlattGRH` from the GRH root
(`scratch/PlattFromGRH.lean`). Odd Goldbach gives every even `n ≥ 8` as four primes; binary Goldbach is not reached. -/

set_option autoImplicit false

namespace RH.GoldbachInput

/-- `n` is a sum of three primes. -/
def IsSumOfThreePrimes (n : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

/-- `n` is a sum of two primes. -/
def IsSumOfTwoPrimes (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

/-- The ternary Goldbach conjecture: every odd `n > 5` is a sum of three primes. -/
def Statement : Prop :=
  ∀ n : ℕ, Odd n → 5 < n → IsSumOfThreePrimes n

/-- Ternary Goldbach for odd `n ≥ C`. -/
def TernaryGoldbachFrom (C : ℕ) : Prop :=
  ∀ n : ℕ, Odd n → C ≤ n → IsSumOfThreePrimes n

/-- `n` is a sum of four primes. -/
def IsSumOfFourPrimes (n : ℕ) : Prop :=
  ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p + q + r + s = n

/-- Binary Goldbach: every even `n ≥ 4` is a sum of two primes. -/
def BinaryGoldbach : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n → IsSumOfTwoPrimes n

/-- Ternary Goldbach from `C` gives every even `n ≥ C + 3` as a sum of four primes (`n = 3 + (n − 3)`). With
`C = 10²⁷` its input is calr3's large-`n` theorem, which needs only `PlattGRH`. -/
theorem four_of_ternaryFrom {C : ℕ} (h : TernaryGoldbachFrom C) (n : ℕ) (he : Even n)
    (hn : C + 3 ≤ n) : IsSumOfFourPrimes n := by
  obtain ⟨k, hk⟩ := he
  obtain ⟨p, q, r, hp, hq, hr, hs⟩ := h (n - 3) ⟨k - 2, by omega⟩ (by omega)
  exact ⟨p, q, r, 3, hp, hq, hr, Nat.prime_three, by omega⟩

/-- Ternary Goldbach gives every even `n ≥ 8` as a sum of four primes. -/
theorem four_of_ternary (h : Statement) (n : ℕ) (he : Even n) (hn : 8 ≤ n) :
    IsSumOfFourPrimes n := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn'
  · exact ⟨2, 2, 2, 2, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, rfl⟩
  · obtain ⟨k, hk⟩ := he
    obtain ⟨p, q, r, hp, hq, hr, hs⟩ := h (n - 3) ⟨k - 2, by omega⟩ (by omega)
    exact ⟨p, q, r, 3, hp, hq, hr, Nat.prime_three, by omega⟩

/-- Ternary Goldbach gives every even `n ≥ 4` as a sum of two primes (`4`, `6`) or of four primes. -/
theorem two_or_four_of_ternary (h : Statement) (n : ℕ) (he : Even n) (hn : 4 ≤ n) :
    IsSumOfTwoPrimes n ∨ IsSumOfFourPrimes n := by
  obtain ⟨k, hk⟩ := he
  rcases (by omega : n = 4 ∨ n = 6 ∨ 8 ≤ n) with rfl | rfl | h8
  · exact Or.inl ⟨2, 2, Nat.prime_two, Nat.prime_two, rfl⟩
  · exact Or.inl ⟨3, 3, Nat.prime_three, Nat.prime_three, rfl⟩
  · exact Or.inr (four_of_ternary h n ⟨k, hk⟩ h8)

/-- Binary Goldbach gives ternary Goldbach (`n = (n − 3) + 3`): the even statement is the stronger one. -/
theorem ternary_of_binary (h : BinaryGoldbach) : Statement := by
  intro n ho hn
  obtain ⟨k, hk⟩ := ho
  obtain ⟨p, q, hp, hq, hs⟩ := h (n - 3) ⟨k - 1, by omega⟩ (by omega)
  exact ⟨p, q, 3, hp, hq, Nat.prime_three, by omega⟩

end RH.GoldbachInput

#print axioms RH.GoldbachInput.four_of_ternaryFrom
#print axioms RH.GoldbachInput.four_of_ternary
#print axioms RH.GoldbachInput.two_or_four_of_ternary
#print axioms RH.GoldbachInput.ternary_of_binary
