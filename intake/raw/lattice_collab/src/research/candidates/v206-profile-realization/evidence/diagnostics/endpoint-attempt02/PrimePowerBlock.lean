import ClockAlgebra

/-! The bounded prime-power divisibility step for the V206 physical-lattice proof. -/
namespace DesertOctavian.V206

/-- One of the two diagonal coordinate blocks vanishes. -/
def blockZero (z : Fin 4 → ℤ) : Prop :=
  (z 0 = 0 ∧ z 1 = 0) ∨ (z 2 = 0 ∧ z 3 = 0)

/-- All products across the two diagonal blocks are divisible by the norm. -/
def crossDiv (n : ℕ) (z : Fin 4 → ℤ) : Prop :=
  (n : ℤ) ∣ z 0 * z 2 ∧ (n : ℤ) ∣ z 0 * z 3 ∧
  (n : ℤ) ∣ z 1 * z 2 ∧ (n : ℤ) ∣ z 1 * z 3

/-- Cancel a factor prime to a prime power, in integer coordinates. -/
theorem primePower_dvd_of_dvd_mul (p e : ℕ) (hp : p.Prime) (a b : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) (hab : ((p ^ e : ℕ) : ℤ) ∣ a * b) :
    ((p ^ e : ℕ) : ℤ) ∣ b := by
  apply Int.dvd_of_dvd_mul_right_of_gcd_one hab
  change Nat.gcd (Int.natAbs ((p ^ e : ℕ) : ℤ)) a.natAbs = 1
  simpa only [Int.natAbs_natCast] using
    (hp.coprime_pow_of_not_dvd (m := e) (Int.natCast_dvd.not.mp ha)).symm

/-- A norm multiple lying below the coordinate-square bound must be zero. -/
theorem eq_zero_of_norm_dvd_of_sq_le (n : ℕ) (hn : 5 ≤ n) (a : ℤ)
    (ha : (n : ℤ) ∣ a) (hsq : a ^ 2 ≤ 4 * (n : ℤ)) : a = 0 := by
  rcases ha with ⟨k, rfl⟩
  by_cases hk : k = 0
  · simp [hk]
  have hk1 : 1 ≤ k ^ 2 := by
    have := sq_pos_of_ne_zero hk
    omega
  have hn5 : (5 : ℤ) ≤ n := by exact_mod_cast hn
  have hmul := mul_nonneg (sq_nonneg (n : ℤ)) (sub_nonneg.mpr hk1)
  have hlarge : (n : ℤ) ^ 2 ≤ ((n : ℤ) * k) ^ 2 := by nlinarith
  nlinarith

/-- The primitive prime-power block obstruction, independent of oddness. -/
theorem primePower_block_zero (p e : ℕ) (hp : p.Prime) (hn : 5 ≤ p ^ e)
    (z : Fin 4 → ℤ) (hunit : ∃ i, ¬ (p : ℤ) ∣ z i)
    (hcross : crossDiv (p ^ e) z)
    (hsq : ∀ i, (z i) ^ 2 ≤ 4 * ((p ^ e : ℕ) : ℤ)) : blockZero z := by
  rcases hcross with ⟨h02, h03, h12, h13⟩
  have hz {i j : Fin 4} (hi : ¬ (p : ℤ) ∣ z i)
      (hij : ((p ^ e : ℕ) : ℤ) ∣ z i * z j) : z j = 0 :=
    eq_zero_of_norm_dvd_of_sq_le (p ^ e) hn (z j)
      (primePower_dvd_of_dvd_mul p e hp (z i) (z j) hi hij) (hsq j)
  rcases hunit with ⟨i, hi⟩
  fin_cases i
  · exact Or.inr ⟨hz hi h02, hz hi h03⟩
  · exact Or.inr ⟨hz hi h12, hz hi h13⟩
  · exact Or.inl ⟨hz hi (by simpa only [mul_comm (z 0) (z 2)] using h02),
      hz hi (by simpa only [mul_comm (z 1) (z 2)] using h12)⟩
  · exact Or.inl ⟨hz hi (by simpa only [mul_comm (z 0) (z 3)] using h03),
      hz hi (by simpa only [mul_comm (z 1) (z 3)] using h13)⟩

/-- Coprime norm cancellation for an integer cross-coordinate transport equation. -/
theorem dvd_of_coprime_scaled_eq (n m : ℕ) (hnm : Nat.Coprime n m) (a b : ℤ)
    (h : (n : ℤ) * a = -(m : ℤ) * b) : (n : ℤ) ∣ b := by
  have hmul : (n : ℤ) ∣ (m : ℤ) * b := by
    apply Int.dvd_neg.mp
    rw [← neg_mul, ← h]
    exact dvd_mul_right _ _
  apply Int.dvd_of_dvd_mul_right_of_gcd_one hmul
  simpa only [Int.gcd, Int.natAbs_natCast] using hnm

/-- Cancel the lattice denominator two at an odd prime. -/
theorem prime_dvd_of_dvd_two_mul (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (z : ℤ) (hz : (p : ℤ) ∣ 2 * z) : (p : ℤ) ∣ z := by
  apply Int.dvd_of_dvd_mul_right_of_gcd_one hz
  change Nat.gcd p 2 = 1
  exact (Nat.coprime_primes hp Nat.prime_two).mpr hp2

end DesertOctavian.V206
