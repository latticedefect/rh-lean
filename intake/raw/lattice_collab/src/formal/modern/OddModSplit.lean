import Mathlib

/-!
For every positive odd modulus, minus one is the sum of two squares.
The construction lifts a nonzero prime-field coordinate through every prime
power, then combines coprime factors by the Chinese remainder theorem.
-/

namespace DesertOctavian.V173

/-- Choose integer representatives of a prime-field solution with its first
coordinate nonzero, interchanging the two coordinates when necessary. -/
theorem prime_integer_split (p : ℕ) (hp : p.Prime) :
    ∃ a b : ℤ, (p : ℤ) ∣ a ^ 2 + b ^ 2 + 1 ∧ (a : ZMod p) ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨A, B, hab⟩ := ZMod.sq_add_sq p (-1)
  have hn : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h
    push_neg at h
    simp [h.1, h.2] at hab
  have lift (A B : ZMod p) (heq : A ^ 2 + B ^ 2 = -1) (ha : A ≠ 0) :
      ∃ a b : ℤ, (p : ℤ) ∣ a ^ 2 + b ^ 2 + 1 ∧ (a : ZMod p) ≠ 0 := by
    refine ⟨A.val, B.val, ?_, ?_⟩
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      simpa using (add_eq_zero_iff_eq_neg.mpr heq)
    · simpa using ha
  rcases hn with ha | hb
  · exact lift A B hab ha
  · exact lift B A (by simpa [add_comm] using hab) hb

/-- A solution with first coordinate nonzero modulo an odd prime lifts through
every positive prime power. This is the explicit one-coordinate correction. -/
theorem prime_power_integer_split (p : ℕ) (hp : p.Prime) (hodd : Odd p) (k : ℕ) :
    ∃ a b : ℤ, (p : ℤ) ^ (k + 1) ∣ a ^ 2 + b ^ 2 + 1 ∧ (a : ZMod p) ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero => simpa using prime_integer_split p hp
  | succ k ih =>
    obtain ⟨a, b, ⟨c, hc⟩, ha⟩ := ih
    have htwo : (2 : ZMod p) ≠ 0 := by
      intro h
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
      have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one
      subst p
      norm_num at hodd
    let d : ℤ := ((-(c : ZMod p) / (2 * (a : ZMod p))).val : ℤ)
    have hdcast : (d : ZMod p) = -(c : ZMod p) / (2 * (a : ZMod p)) := by
      simp [d]
    have hcorr : (p : ℤ) ∣ c + 2 * a * d := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [hdcast, mul_div_cancel₀ _ (mul_ne_zero htwo ha)]
      exact add_neg_cancel _
    obtain ⟨e, he⟩ := hcorr
    refine ⟨a + (p : ℤ) ^ (k + 1) * d, b, ?_, ?_⟩
    · refine ⟨e + (p : ℤ) ^ k * d ^ 2, ?_⟩
      calc
        (a + (p : ℤ) ^ (k + 1) * d) ^ 2 + b ^ 2 + 1 =
            (p : ℤ) ^ (k + 1) * (c + 2 * a * d + (p : ℤ) ^ (k + 1) * d ^ 2) := by
          nlinarith [hc]
        _ = (p : ℤ) ^ (k + 1 + 1) * (e + (p : ℤ) ^ k * d ^ 2) := by
          rw [he]
          ring
    · simpa [pow_succ] using ha

/-- Prime powers of every exponent are covered, including exponent zero. -/
theorem prime_power_split (p : ℕ) (hp : p.Prime) (hodd : Odd p) (k : ℕ) :
    ∃ A B : ZMod (p ^ k), A ^ 2 + B ^ 2 = -1 := by
  cases k with
  | zero =>
    change ∃ A B : ZMod 1, A ^ 2 + B ^ 2 = -1
    exact ⟨0, 0, Subsingleton.elim _ _⟩
  | succ k =>
    obtain ⟨a, b, hd, _⟩ := prime_power_integer_split p hp hodd k
    refine ⟨a, b, ?_⟩
    have hz : ((a ^ 2 + b ^ 2 + 1 : ℤ) : ZMod (p ^ (k + 1))) = 0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      simpa using hd
    push_cast at hz
    exact add_eq_zero_iff_eq_neg.mp hz

/-- Combine two actual residue pairs across coprime moduli. -/
theorem coprime_split (m n : ℕ) (hmn : m.Coprime n)
    (hm : ∃ A B : ZMod m, A ^ 2 + B ^ 2 = -1)
    (hn : ∃ A B : ZMod n, A ^ 2 + B ^ 2 = -1) :
    ∃ A B : ZMod (m * n), A ^ 2 + B ^ 2 = -1 := by
  obtain ⟨A, B, hab⟩ := hm
  obtain ⟨C, D, hcd⟩ := hn
  let e := ZMod.chineseRemainder hmn
  refine ⟨e.symm (A, C), e.symm (B, D), ?_⟩
  apply e.injective
  simp only [map_add, map_pow, RingEquiv.apply_symm_apply, map_neg, map_one]
  exact Prod.ext hab hcd

/-- Minus one is a sum of two squares for every positive odd modulus, including
one and arbitrary repeated prime factors. -/
theorem exists_sq_add_sq_eq_neg_one (m : ℕ) (hm : 0 < m) (hodd : Odd m) :
    ∃ A B : ZMod m, A ^ 2 + B ^ 2 = -1 := by
  have hall : ∀ m : ℕ, 0 < m → Odd m → ∃ A B : ZMod m, A ^ 2 + B ^ 2 = -1 := by
    apply Nat.recOnPosPrimePosCoprime
    · intro p k hp hk _ hpk
      exact prime_power_split p hp ((Nat.odd_pow_iff hk.ne').mp hpk) k
    · intro h
      omega
    · intro _ _
      exact ⟨0, 0, Subsingleton.elim _ _⟩
    · intro a b _ _ hab ha hb _ hodd
      exact coprime_split a b hab (ha (by omega) (Nat.odd_mul.mp hodd).1)
        (hb (by omega) (Nat.odd_mul.mp hodd).2)
  exact hall m hm hodd

end DesertOctavian.V173
