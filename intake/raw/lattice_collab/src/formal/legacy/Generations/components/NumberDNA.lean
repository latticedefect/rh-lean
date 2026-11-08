import Mathlib

/-!
# Number DNA: what × and + do to the prime-exponent vector (2026-10-28 (24))

The DNA of `n` is its prime-exponent vector (`Nat.factorization`).

* `dna_mul`: multiplication ADDS DNA, `(a·b).factorization = a.factorization + b.factorization`.
* **`dna_add`**: addition keeps only the shared DNA. With `g = gcd(a, b)`, `a = g·a'`, `b = g·b'`, the sum is
  `a + b = g·(a' + b')` and the new part `a' + b'` is coprime to `a'·b'`. The sum's DNA is the shared DNA `g`, plus brand
  new DNA that can only reuse primes of `g`.
* `dna_add_coprime`, `dna_sub_coprime`: for coprime `a, b`, the DNA of `a + b` (and of `a - b`) shares no prime with
  `a·b`. Addition of coprime numbers never acts like multiplication.
* `dna_sub`: subtraction keeps only the shared DNA, `a - b = g·(a' - b')` with the new part coprime to `a'·b'`.
* **`dna_sub_silent_iff`**: for coprime `a > b`, the difference brings no new prime exactly when `a - b = 1` (neighbours).
  **`dna_add_never_silent`**: for coprime `a, b ≥ 1`, the sum always brings a new prime.
* `dna_pow`: exponentiation scales DNA, `(n^k).factorization = k • n.factorization`.
* `dna_square_even`, **`dna_sqrt_irrational`**: a square's exponents are all even, so one odd exponent makes `√n`
  irrational. The square root halves the DNA, and an odd exponent has no integer half.
* Changing the unit (`unitLattice u = uℤ`): `unitLattice_add_mem` (+ works for every unit);
  **`unitLattice_ring_iff`** (closed under × with `1` inside ⇔ `u = 1`); **`unitLattice_selfDual_iff`**
  (`uℤ = (1/u)ℤ`, its Poisson dual, ⇔ `u = 1`); `third_mul_third_not_mem` (with unit `1/3`, `1/9` leaves the lattice).
* **`unitLattice_mul_mem_iff_rat`**: for a rational unit `p/q` (lowest terms) a product of lattice points closes exactly
  when `q ∣ k·l` (unit `1/3`: 5/9 of pairs; unit `3/2`: 3/4). **`unitLattice_mul_not_mem_of_irrational`**: an irrational
  unit never closes under ×; `sqrt_two_mul_not_mem`, `inv_pi_mul_not_mem` for the units `√2` and `1/π`.
* **`unitLattice_selfDual_const_iff`**: `uℤ = (c/u)ℤ ⇔ u² = c` (pairing `e^{2πixy}`: ℤ; pairing `e^{ixy}`: `√(2π)ℤ`).
  `unitLattice_inter_of_coprime`: `(au)ℤ ∩ (bu)ℤ = (abu)ℤ` for coprime `a, b`; `3π/2, 2π/3` meet on `6πℤ`, `2e/3, 3e/2` on `6eℤ`.
* **`irrational_exp_one`** (`e` is irrational, Euler's argument), `irrational_e_units`, `irrational_pi_units`,
  `five_units_mul_never_closes` (`3π/2, 2π/3, 1/e, 2e/3, 3e/2`).
* `square_lattice_count`, `square_ring_count`: the square of half-side `m` holds exactly `(2m+1)²` lattice points, and
  ring `m` exactly `8m`. The square is the shape of +; a circle's count wobbles (Gauss circle problem).
-/

namespace Generations


/-- **Multiplication adds DNA.** The prime-exponent vector of a product is the sum of the vectors. -/
theorem dna_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).factorization = a.factorization + b.factorization :=
  Nat.factorization_mul ha hb

/-- **Addition keeps only the shared DNA.** With `g = gcd(a, b)`, `a = g·a'`, `b = g·b'`, the sum is
`a + b = g·(a' + b')`, and the new part `a' + b'` shares no prime with `a'` or `b'`. -/
theorem dna_add (a b : ℕ) :
    ∃ a' b' : ℕ, Nat.Coprime a' b' ∧ a = a' * Nat.gcd a b ∧ b = b' * Nat.gcd a b ∧
      a + b = (a' + b') * Nat.gcd a b ∧ Nat.Coprime (a' + b') (a' * b') := by
  obtain ⟨a', b', hcop, ha, hb⟩ := Nat.exists_coprime a b
  refine ⟨a', b', hcop, ha, hb, by rw [add_mul, ← ha, ← hb], ?_⟩
  apply Nat.Coprime.mul_right
  · have := (Nat.coprime_add_self_left (m := b') (n := a')).mpr hcop.symm
    rwa [add_comm] at this
  · exact (Nat.coprime_add_self_left (m := a') (n := b')).mpr hcop

/-- **Coprime numbers: a sum's DNA is entirely new.** If `gcd(a, b) = 1` then `a + b` shares no prime with `a·b`. -/
theorem dna_add_coprime {a b : ℕ} (hab : Nat.Coprime a b) : Nat.Coprime (a + b) (a * b) := by
  apply Nat.Coprime.mul_right
  · have := (Nat.coprime_add_self_left (m := b) (n := a)).mpr hab.symm
    rwa [add_comm] at this
  · exact (Nat.coprime_add_self_left (m := a) (n := b)).mpr hab

/-- **Subtraction too.** If `gcd(a, b) = 1` and `b ≤ a` then `a - b` shares no prime with `a·b`. -/
theorem dna_sub_coprime {a b : ℕ} (hab : Nat.Coprime a b) (hba : b ≤ a) : Nat.Coprime (a - b) (a * b) := by
  apply Nat.Coprime.mul_right
  · exact (Nat.coprime_self_sub_left hba).mpr hab.symm
  · exact (Nat.coprime_sub_self_left hba).mpr hab


/-- Non-vacuity of the coprime laws: `3` and `5` are coprime, with `3 ≤ 5`. -/
theorem dna_coprime_nonvacuous : Nat.Coprime 5 3 ∧ 3 ≤ 5 := by decide

/-- **Subtraction keeps only the shared DNA.** With `g = gcd(a, b)` and `b ≤ a`: `a - b = g·(a' - b')`, and the new part
`a' - b'` shares no prime with `a'·b'`. -/
theorem dna_sub {a b : ℕ} (hba : b ≤ a) :
    ∃ a' b' : ℕ, Nat.Coprime a' b' ∧ a = a' * Nat.gcd a b ∧ b = b' * Nat.gcd a b ∧
      a - b = (a' - b') * Nat.gcd a b ∧ Nat.Coprime (a' - b') (a' * b') := by
  rcases Nat.eq_zero_or_pos (Nat.gcd a b) with hg | hg
  · obtain ⟨rfl, rfl⟩ := Nat.gcd_eq_zero_iff.mp hg
    exact ⟨1, 1, Nat.coprime_one_left 1, by simp, by simp, by simp, by simp⟩
  · obtain ⟨a', b', hcop, ha, hb⟩ := Nat.exists_coprime a b
    have hle : b' ≤ a' := by
      have : b' * Nat.gcd a b ≤ a' * Nat.gcd a b := by rw [← ha, ← hb]; exact hba
      exact Nat.le_of_mul_le_mul_right this hg
    exact ⟨a', b', hcop, ha, hb, by rw [Nat.sub_mul, ← ha, ← hb], dna_sub_coprime hcop hle⟩

/-- **When subtraction is silent.** For coprime `a > b`, the difference `a - b` is built only from primes of `a·b`
(no new DNA) exactly when `a - b = 1`: the neighbours. -/
theorem dna_sub_silent_iff {a b : ℕ} (hab : Nat.Coprime a b) (hba : b < a) :
    (∀ p : ℕ, p.Prime → p ∣ a - b → p ∣ a * b) ↔ a - b = 1 := by
  constructor
  · intro h
    by_contra hne
    have h2 : 2 ≤ a - b := by omega
    have hp := Nat.minFac_prime (by omega : a - b ≠ 1)
    have hdvd := Nat.minFac_dvd (a - b)
    have hpab := h _ hp hdvd
    have hcop := dna_sub_coprime hab hba.le
    have h1 := Nat.dvd_gcd hdvd hpab
    rw [hcop] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  · intro h p hp hdvd
    rw [h] at hdvd
    exact absurd (Nat.le_of_dvd one_pos hdvd) (by have := hp.two_le; omega)

/-- **Addition is never silent.** For coprime `a, b ≥ 1`, the sum `a + b` always carries a prime that divides neither
`a` nor `b`. -/
theorem dna_add_never_silent {a b : ℕ} (hab : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a + b ∧ ¬ p ∣ a * b := by
  have hp := Nat.minFac_prime (by omega : a + b ≠ 1)
  refine ⟨_, hp, Nat.minFac_dvd _, fun hpab => ?_⟩
  have hcop := dna_add_coprime hab
  have := Nat.dvd_gcd (Nat.minFac_dvd (a + b)) hpab
  rw [hcop] at this
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

/-- Non-vacuity: `(5, 4)` is a silent coprime difference and `(3, 5)` a coprime sum. -/
theorem dna_silence_nonvacuous : Nat.Coprime 5 4 ∧ 4 < 5 ∧ 5 - 4 = 1 ∧ Nat.Coprime 3 5 := by decide

/-- **Exponentiation scales DNA.** The exponent vector of `n^k` is `k` times that of `n`. -/
theorem dna_pow (n k : ℕ) : (n ^ k).factorization = k • n.factorization :=
  Nat.factorization_pow n k

/-- **A square's DNA is even.** Every prime exponent of `m·m` is even. -/
theorem dna_square_even (m p : ℕ) : Even ((m * m).factorization p) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Nat.factorization_mul hm.ne' hm.ne', Finsupp.add_apply]
    exact ⟨_, rfl⟩

/-- **One odd exponent sends the square root out of the rationals.** If some prime exponent of `n` is odd, `√n` is
irrational: the square root halves the DNA, and an odd exponent has no integer half. -/
theorem dna_sqrt_irrational {n p : ℕ} (hodd : Odd (n.factorization p)) : Irrational (√(n : ℝ)) := by
  rw [irrational_sqrt_natCast_iff]
  rintro ⟨m, rfl⟩
  exact (Nat.not_even_iff_odd.mpr hodd) (dna_square_even m p)

/-- Non-vacuity: `2` has the odd exponent `1` at `p = 2`. -/
theorem dna_sqrt_nonvacuous : Odd ((2 : ℕ).factorization 2) := by
  rw [Nat.Prime.factorization_self Nat.prime_two]; decide

/-! ### Changing the unit: + is scale-free, × and self-duality pick the unit 1 -/


/-- The lattice of multiples of a unit `u`: `uℤ = {u·n : n ∈ ℤ}`. -/
def unitLattice (u : ℝ) : Set ℝ := {x | ∃ n : ℤ, x = u * n}

/-- **Addition does not care about the unit.** Every `uℤ` is closed under `+`. -/
theorem unitLattice_add_mem (u : ℝ) {x y : ℝ} (hx : x ∈ unitLattice u) (hy : y ∈ unitLattice u) :
    x + y ∈ unitLattice u := by
  obtain ⟨m, rfl⟩ := hx; obtain ⟨n, rfl⟩ := hy
  exact ⟨m + n, by push_cast; ring⟩

/-- **Multiplication picks the unit.** For `u > 0`, the lattice `uℤ` is closed under `×` and contains the identity `1`
exactly when `u = 1`. With the unit `1/3`, products leave the lattice. -/
theorem unitLattice_ring_iff {u : ℝ} (hu : 0 < u) :
    (u * u ∈ unitLattice u ∧ (1 : ℝ) ∈ unitLattice u) ↔ u = 1 := by
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨k, hk⟩⟩
    have hum : u = m := by
      have := mul_left_cancel₀ hu.ne' hm
      exact this
    rw [hum] at hk hu
    have hm0 : (0 : ℤ) < m := by exact_mod_cast hu
    have hmk : m * k = 1 := by exact_mod_cast hk.symm
    have : m = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hmk with h | h
      · exact h
      · omega
    rw [hum, this]; simp
  · rintro rfl
    exact ⟨⟨1, by simp⟩, ⟨1, by simp⟩⟩

/-- **Self-duality picks the unit.** For `u > 0`, the lattice `uℤ` equals the lattice `(1/u)ℤ` (its Poisson dual)
exactly when `u = 1`: the integers are the only self-dual lattice of this form. -/
theorem unitLattice_selfDual_iff {u : ℝ} (hu : 0 < u) :
    unitLattice u = unitLattice u⁻¹ ↔ u = 1 := by
  constructor
  · intro h
    have h1 : u ∈ unitLattice u⁻¹ := h ▸ ⟨1, by simp⟩
    have h2 : u⁻¹ ∈ unitLattice u := h ▸ ⟨1, by simp⟩
    obtain ⟨m, hm⟩ := h1
    obtain ⟨n, hn⟩ := h2
    have hm' : u ^ 2 = m := by field_simp at hm; nlinarith [hm]
    have hn' : (n : ℝ) * u ^ 2 = 1 := by field_simp at hn; nlinarith [hn]
    have hmn : (m : ℝ) * n = 1 := by rw [← hm']; linarith
    have hmn' : m * n = 1 := by exact_mod_cast hmn
    have hm0 : (0 : ℝ) < m := by rw [← hm']; positivity
    have hm1 : m = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hmn' with h | h
      · exact h
      · have : (m : ℝ) = -1 := by exact_mod_cast h
        linarith
    have hu2 : u ^ 2 = 1 := by rw [hm', hm1]; simp
    nlinarith [hu2, hu]
  · rintro rfl; simp


/-- **With the unit `1/3`, the unit times itself leaves the lattice.** `(1/3)·(1/3) = 1/9` is not a multiple of `1/3`. -/
theorem third_mul_third_not_mem : (1 / 3 : ℝ) * (1 / 3) ∉ unitLattice (1 / 3) := by
  rintro ⟨n, hn⟩
  have h : (n : ℝ) = 1 / 3 := by linarith
  have h3 : (3 : ℝ) * n = 1 := by rw [h]; norm_num
  have h3' : (3 : ℤ) * n = 1 := by exact_mod_cast h3
  omega

/-- Non-vacuity of the uniqueness theorems: `u = 1` satisfies `0 < u`. -/
theorem unitLattice_nonvacuous : (0 : ℝ) < 1 := one_pos
/-- **A rational unit leaks through its denominator.** For the unit `p/q` (coprime, `p ≠ 0`, `q > 0`), the product of
two lattice points `(p/q)k` and `(p/q)l` lands back on the lattice exactly when `q ∣ k·l`. -/
theorem unitLattice_mul_mem_iff_rat {p q : ℤ} (hp : p ≠ 0) (hq : 0 < q) (hcop : IsCoprime p q) (k l : ℤ) :
    ((p : ℝ) / q * k) * ((p : ℝ) / q * l) ∈ unitLattice ((p : ℝ) / q) ↔ q ∣ k * l := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  constructor
  · rintro ⟨n, hn⟩
    have h1 : (p : ℝ) * (k * l) = q * n := by
      field_simp at hn
      linear_combination hn
    have h2 : p * (k * l) = q * n := by exact_mod_cast h1
    exact hcop.symm.dvd_of_dvd_mul_left ⟨n, h2⟩
  · rintro ⟨m, hm⟩
    refine ⟨p * m, ?_⟩
    have hm' : (k : ℝ) * l = q * m := by exact_mod_cast hm
    calc (p : ℝ) / q * k * ((p : ℝ) / q * l) = (p : ℝ) / q * ((p : ℝ) / q * (k * l)) := by ring
      _ = (p : ℝ) / q * ((p : ℝ) / q * (q * m)) := by rw [hm']
      _ = (p : ℝ) / q * ((p * m : ℤ) : ℝ) := by push_cast; field_simp

/-- **An irrational unit never closes under ×.** If `u` is irrational and `k, l ≠ 0`, the product `(u k)(u l)` is not a
multiple of `u`: it lands on the next level `u²ℤ`, never back on `uℤ`. -/
theorem unitLattice_mul_not_mem_of_irrational {u : ℝ} (hu : Irrational u) {k l : ℤ} (hk : k ≠ 0) (hl : l ≠ 0) :
    (u * k) * (u * l) ∉ unitLattice u := by
  rintro ⟨n, hn⟩
  have hu0 : u ≠ 0 := hu.ne_zero
  have hkl : (k : ℝ) * l ≠ 0 := by exact_mod_cast mul_ne_zero hk hl
  have h1 : u * (k * l) = n := by
    have h0 : u * (u * (k * l)) = u * n := by linear_combination hn
    exact mul_left_cancel₀ hu0 h0
  apply hu
  refine ⟨(n : ℚ) / (k * l), ?_⟩
  push_cast
  rw [eq_comm, eq_div_iff hkl]
  linear_combination h1

/-- The units `√2` and `1/π`: multiplication never returns to the lattice. -/
theorem sqrt_two_mul_not_mem : (√2 * 1) * (√2 * 1) ∉ unitLattice √2 := by
  have := unitLattice_mul_not_mem_of_irrational irrational_sqrt_two (k := 1) (l := 1) one_ne_zero one_ne_zero
  simpa using this

theorem inv_pi_mul_not_mem : (Real.pi⁻¹ * 1) * (Real.pi⁻¹ * 1) ∉ unitLattice Real.pi⁻¹ := by
  have := unitLattice_mul_not_mem_of_irrational irrational_pi.inv (k := 1) (l := 1) one_ne_zero one_ne_zero
  simpa using this

/-- Non-vacuity of the rational law: the unit `3/2` (`3, 2` coprime). -/
theorem unit_three_halves_nonvacuous : (3 : ℤ) ≠ 0 ∧ (0 : ℤ) < 2 ∧ IsCoprime (3 : ℤ) 2 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  exact ⟨1, -1, by norm_num⟩

/-! ### π- and e-units, pairing constants, and the irrationality of e -/
/-- **The self-dual scale depends on the pairing.** For `u, c > 0`: `uℤ = (c/u)ℤ` exactly when `u² = c`. The pairing
`e^{2πixy}` has `c = 1` (self-dual lattice ℤ); the pairing `e^{ixy}` has `c = 2π` (self-dual lattice `√(2π)ℤ`). -/
theorem unitLattice_selfDual_const_iff {u c : ℝ} (hu : 0 < u) (hc : 0 < c) :
    unitLattice u = unitLattice (c / u) ↔ u ^ 2 = c := by
  constructor
  · intro h
    have h1 : u ∈ unitLattice (c / u) := h ▸ ⟨1, by simp⟩
    have h2 : c / u ∈ unitLattice u := h ▸ ⟨1, by simp⟩
    obtain ⟨m, hm⟩ := h1
    obtain ⟨n, hn⟩ := h2
    have hm' : u ^ 2 = c * m := by field_simp at hm; linarith [hm]
    have hn' : c = u ^ 2 * n := by field_simp at hn; linarith [hn]
    have hmn : c * (m * n) = c * 1 := by rw [mul_one]; nlinarith [hm', hn']
    have hmn' : (m : ℝ) * n = 1 := mul_left_cancel₀ hc.ne' hmn
    have hmn'' : m * n = 1 := by exact_mod_cast hmn'
    have hm0 : (0 : ℝ) < m := by
      have : 0 < c * m := by rw [← hm']; positivity
      exact pos_of_mul_pos_right this hc.le
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hmn'' with h1 | h1
    · rw [hm', h1]; simp
    · have : (m : ℝ) = -1 := by exact_mod_cast h1
      linarith
  · intro h
    have : c / u = u := by rw [← h]; field_simp
    rw [this]

/-- **Commensurable units meet on a common lattice.** For `u > 0` and coprime positive `a, b`:
`(a u)ℤ ∩ (b u)ℤ = (a b u)ℤ`. (Units `3π/2 = 9·(π/6)` and `2π/3 = 4·(π/6)` meet exactly on `6πℤ`.) -/
theorem unitLattice_inter_of_coprime {u : ℝ} (hu : 0 < u) {a b : ℤ} (hab : IsCoprime a b) :
    unitLattice (a * u) ∩ unitLattice (b * u) = unitLattice (a * b * u) := by
  ext x
  constructor
  · rintro ⟨⟨m, rfl⟩, ⟨n, hn⟩⟩
    have h1 : (a : ℝ) * m = b * n := by
      have := mul_right_cancel₀ hu.ne' (show (a * m : ℝ) * u = (b * n) * u by linear_combination hn)
      exact this
    have h2 : a * m = b * n := by exact_mod_cast h1
    obtain ⟨t, ht⟩ : b ∣ m := hab.symm.dvd_of_dvd_mul_left ⟨n, h2⟩
    exact ⟨t, by rw [ht]; push_cast; ring⟩
  · rintro ⟨t, rfl⟩
    exact ⟨⟨b * t, by push_cast; ring⟩, ⟨a * t, by push_cast; ring⟩⟩

/-- `3π/2` and `2π/3` written over the common step `π/6`: they meet on `6πℤ`. -/
theorem three_pi_halves_inter_two_pi_thirds :
    unitLattice (3 * Real.pi / 2) ∩ unitLattice (2 * Real.pi / 3) = unitLattice (6 * Real.pi) := by
  have h := unitLattice_inter_of_coprime (u := Real.pi / 6) (by positivity) (a := 9) (b := 4)
    ⟨1, -2, by norm_num⟩
  have e1 : ((9 : ℤ) : ℝ) * (Real.pi / 6) = 3 * Real.pi / 2 := by push_cast; ring
  have e2 : ((4 : ℤ) : ℝ) * (Real.pi / 6) = 2 * Real.pi / 3 := by push_cast; ring
  have e3 : ((9 : ℤ) : ℝ) * ((4 : ℤ) : ℝ) * (Real.pi / 6) = 6 * Real.pi := by push_cast; ring
  rw [e1, e2, e3] at h
  exact h

section EIrrational
open Finset

/-- **`e` is irrational** (Euler). If `e = a/b`, then `b!·(e - Σ_{m ≤ b} 1/m!)` would be an integer strictly between
`0` and `1`. -/
theorem irrational_exp_one : Irrational (Real.exp 1) := by
  rintro ⟨q, hq⟩
  have hpos : (0 : ℝ) < q := by rw [hq]; exact Real.exp_pos 1
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hpos
  set b := q.den with hb
  have hb1 : 1 ≤ b := q.den_pos
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (q.num : ℤ) = a := ⟨q.num.toNat, (Int.toNat_of_nonneg (Rat.num_pos.mpr hq0).le).symm⟩
  have he : Real.exp 1 = (a : ℝ) / b := by
    rw [← hq, ← Rat.num_div_den q, ha]; push_cast; rfl
  set n := b + 1 with hn
  set S : ℝ := ∑ m ∈ range n, (1 : ℝ) ^ m / (m.factorial : ℝ) with hS
  have hup : Real.exp 1 ≤ S + 1 ^ n * (n + 1) / (n.factorial * n) :=
    Real.exp_bound' zero_le_one le_rfl (by omega)
  have hlow : S + 1 / (n.factorial : ℝ) ≤ Real.exp 1 := by
    have := Real.sum_le_exp_of_nonneg (x := 1) zero_le_one (n + 1)
    rw [sum_range_succ] at this
    simpa [hS] using this
  -- integrality
  have hK : (b.factorial : ℝ) * S = ((∑ m ∈ range n, b.factorial / m.factorial : ℕ) : ℝ) := by
    rw [hS, mul_sum]; push_cast
    refine sum_congr rfl fun m hm => ?_
    have hm' : m ≤ b := by rw [mem_range] at hm; omega
    rw [Nat.cast_div (Nat.factorial_dvd_factorial hm') (by positivity)]
    simp; ring
  have hA : (b.factorial : ℝ) * Real.exp 1 = ((a * (b - 1).factorial : ℕ) : ℝ) := by
    rw [he]
    have hbf : b.factorial = b * (b - 1).factorial := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega]
      rw [Nat.factorial_succ, show b - 1 + 1 = b by omega]
    rw [hbf]; push_cast
    have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    field_simp
  set K : ℕ := ∑ m ∈ range n, b.factorial / m.factorial
  set A : ℕ := a * (b - 1).factorial
  have hnf : (n.factorial : ℝ) = (b.factorial : ℝ) * n := by
    rw [hn, Nat.factorial_succ]; push_cast; ring
  have hbfpos : (0 : ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
  have hnpos : (0 : ℝ) < n := by positivity
  -- 0 < A - K < 1
  have hgap_lo : (0 : ℝ) < (A : ℝ) - K := by
    rw [← hA, ← hK]
    have : (b.factorial : ℝ) * (1 / (n.factorial : ℝ)) ≤ (b.factorial : ℝ) * (Real.exp 1 - S) :=
      mul_le_mul_of_nonneg_left (by linarith) hbfpos.le
    have hpos' : 0 < (b.factorial : ℝ) * (1 / (n.factorial : ℝ)) := by positivity
    nlinarith
  have hgap_hi : (A : ℝ) - K < 1 := by
    rw [← hA, ← hK]
    have h1 : (b.factorial : ℝ) * (Real.exp 1 - S) ≤ (b.factorial : ℝ) * (1 ^ n * (n + 1) / (n.factorial * n)) :=
      mul_le_mul_of_nonneg_left (by linarith) hbfpos.le
    have h2 : (b.factorial : ℝ) * (1 ^ n * (n + 1) / (n.factorial * n)) = (n + 1) / (n * n) := by
      rw [hnf, one_pow]; field_simp
    have h3 : ((n : ℝ) + 1) / (n * n) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      nlinarith
    nlinarith
  have hint : (0 : ℤ) < (A : ℤ) - K ∧ (A : ℤ) - K < 1 := by
    constructor
    · exact_mod_cast hgap_lo
    · exact_mod_cast hgap_hi
  omega

end EIrrational

/-- The `e`-units are irrational: `1/e`, `2e/3`, `3e/2`. -/
theorem irrational_e_units :
    Irrational (Real.exp 1)⁻¹ ∧ Irrational (2 * Real.exp 1 / 3) ∧ Irrational (3 * Real.exp 1 / 2) := by
  refine ⟨irrational_exp_one.inv, ?_, ?_⟩
  · have := (irrational_ratCast_mul_iff (q := (2 / 3 : ℚ))).mpr ⟨by norm_num, irrational_exp_one⟩
    convert this using 1; push_cast; ring
  · have := (irrational_ratCast_mul_iff (q := (3 / 2 : ℚ))).mpr ⟨by norm_num, irrational_exp_one⟩
    convert this using 1; push_cast; ring

/-- The `π`-units are irrational: `3π/2`, `2π/3`. -/
theorem irrational_pi_units : Irrational (3 * Real.pi / 2) ∧ Irrational (2 * Real.pi / 3) := by
  constructor
  · have := (irrational_ratCast_mul_iff (q := (3 / 2 : ℚ))).mpr ⟨by norm_num, irrational_pi⟩
    convert this using 1; push_cast; ring
  · have := (irrational_ratCast_mul_iff (q := (2 / 3 : ℚ))).mpr ⟨by norm_num, irrational_pi⟩
    convert this using 1; push_cast; ring


/-- `2e/3` and `3e/2` written over the common step `e/6`: they meet on `6eℤ`. -/
theorem two_e_thirds_inter_three_e_halves :
    unitLattice (3 * Real.exp 1 / 2) ∩ unitLattice (2 * Real.exp 1 / 3) = unitLattice (6 * Real.exp 1) := by
  have h := unitLattice_inter_of_coprime (u := Real.exp 1 / 6) (by positivity) (a := 9) (b := 4)
    ⟨1, -2, by norm_num⟩
  have e1 : ((9 : ℤ) : ℝ) * (Real.exp 1 / 6) = 3 * Real.exp 1 / 2 := by push_cast; ring
  have e2 : ((4 : ℤ) : ℝ) * (Real.exp 1 / 6) = 2 * Real.exp 1 / 3 := by push_cast; ring
  have e3 : ((9 : ℤ) : ℝ) * ((4 : ℤ) : ℝ) * (Real.exp 1 / 6) = 6 * Real.exp 1 := by push_cast; ring
  rw [e1, e2, e3] at h
  exact h

/-- **The owner's five units never close under ×**: `3π/2, 2π/3, 1/e, 2e/3, 3e/2`. -/
theorem five_units_mul_never_closes :
    (3 * Real.pi / 2 * 1) * (3 * Real.pi / 2 * 1) ∉ unitLattice (3 * Real.pi / 2) ∧
    (2 * Real.pi / 3 * 1) * (2 * Real.pi / 3 * 1) ∉ unitLattice (2 * Real.pi / 3) ∧
    ((Real.exp 1)⁻¹ * 1) * ((Real.exp 1)⁻¹ * 1) ∉ unitLattice (Real.exp 1)⁻¹ ∧
    (2 * Real.exp 1 / 3 * 1) * (2 * Real.exp 1 / 3 * 1) ∉ unitLattice (2 * Real.exp 1 / 3) ∧
    (3 * Real.exp 1 / 2 * 1) * (3 * Real.exp 1 / 2 * 1) ∉ unitLattice (3 * Real.exp 1 / 2) := by
  obtain ⟨p1, p2⟩ := irrational_pi_units
  obtain ⟨q1, q2, q3⟩ := irrational_e_units
  have k := @unitLattice_mul_not_mem_of_irrational
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  first
    | simpa using k p1 (k := 1) (l := 1) one_ne_zero one_ne_zero
    | simpa using k p2 (k := 1) (l := 1) one_ne_zero one_ne_zero
    | simpa using k q1 (k := 1) (l := 1) one_ne_zero one_ne_zero
    | simpa using k q2 (k := 1) (l := 1) one_ne_zero one_ne_zero
    | simpa using k q3 (k := 1) (l := 1) one_ne_zero one_ne_zero

/-! ### The square counts the lattice exactly -/


/-- **The square counts the integer lattice exactly.** The lattice points with `max(|x|,|y|) ≤ m` number exactly
`(2m+1)²`. (A circle of radius `m` has no such formula: its count is `πm²` plus a wobbling error.) -/
theorem square_lattice_count (m : ℕ) :
    ((Finset.Icc (-(m : ℤ)) m) ×ˢ (Finset.Icc (-(m : ℤ)) m)).card = (2 * m + 1) ^ 2 := by
  rw [Finset.card_product, Int.card_Icc]
  have : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
  rw [this, sq]

/-- **Each square ring holds exactly `8m` lattice points** (the rings of the Ulam spiral). -/
theorem square_ring_count {m : ℕ} (hm : 1 ≤ m) : (2 * m + 1) ^ 2 - (2 * (m - 1) + 1) ^ 2 = 8 * m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring_nf
  omega

end Generations
