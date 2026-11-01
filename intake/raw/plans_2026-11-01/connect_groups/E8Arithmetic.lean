import Mathlib

/-!
# E₈, the Coxeter number 30 and the arithmetic of primes mod 30 (connect_groups, 2026-11-01)
Tom: "167 is not the whole story but it shows us the map". What is *true* and finite here:

* `coxE8` (the product of the eight simple reflections, from `GoldenFive`) is an isometry of the E₈ Cartan matrix
  `cartanE8` (found by solving for the invariant forms; unimodular, entries `0, −1`, diagonal `2`), has order exactly 30
  (`coxE8_orderOf`), and **its characteristic polynomial is the 30th cyclotomic polynomial** (`coxE8_charpoly`). Hence its
  eigenvalues are `ζ^m` with `m` coprime to 30: **the E₈ exponents are exactly the units mod 30**
  (`coxE8_eigenvalue_iff`, `e8Exponents_eq_units`); the count is `φ(30) = 8` = rank; `Σ m = 120` = #positive roots.
* `goldE8 = C⁶ + C⁻⁶` is `C⁶ + C²⁴`, `C⁶` has order 5 with `Φ₅(C⁶) = 0`, so `goldE8² + goldE8 − 1 = 0` *conceptually*
  (`golden_of_cyclotomic_five`), and `goldE8` is self-adjoint for the E₈ form (so `ℤ[φ]` acts by self-adjoint operators).
* Primes `p > 5` lie in exponent classes (`prime_mod_thirty_mem`); the H₄ classes `{1, 11, 19, 29}` are those with
  `p ≡ ±1 mod 5` (`h4_iff`). The Cunningham chain `41 → 83 → 167` has residues `11, 23, 17` mod 30 and **cannot be extended**
  because `p ≡ 11 mod 30 ⇒ 5 ∣ 8p + 7` (`cunningham_terminates`): this is the arithmetic of `30 = 2·3·5`, not of E₈.
* McKay: the affine `Ẽ₆, Ẽ₇, Ẽ₈, D̃₄` Cartan matrices kill their mark vectors and `Σ mark² = 24, 48, 120, 8`
  (the orders of `2T, 2O, 2I, Q₈`); identifying the marks with the irreducible dimensions is McKay's theorem (cited, not
  proved here).
Mathlib only; kernel certificates (`decide +kernel`); no `sorry`. Intake (not built).
-/

open Matrix Polynomial

namespace RH.Connect.E8Arithmetic

/-! ## The matrices -/

/-- The E₈ Coxeter element in the simple-root basis (verbatim from `GoldenFive`). -/
def coxE8 : Matrix (Fin 8) (Fin 8) ℤ := !![0, 1, 0, 0, 0, 0, 0, -1; 0, 0, 1, 0, 0, 0, 0, -1; 1, 1, 0, 0, 0, 0, 0, -1;
  0, 1, 1, 0, 0, 0, 0, -1; 0, 0, 0, 1, 0, 0, 0, -1; 0, 0, 0, 0, 1, 0, 0, -1; 0, 0, 0, 0, 0, 1, 0, -1;
  0, 0, 0, 0, 0, 0, 1, -1]

/-- `C⁶ + C⁻⁶ = C⁶ + C²⁴` (verbatim from `GoldenFive`). -/
def goldE8 : Matrix (Fin 8) (Fin 8) ℤ := !![0, 0, 0, 0, 1, -1, 0, 0; 0, -1, 0, 1, 0, 0, 0, -1; 0, 0, 0, 0, 1, 0, -1, 0;
  0, 0, 0, 0, 1, 0, 0, -1; 0, -1, 0, 1, 0, 0, 0, 0; -1, -1, 0, 1, 1, -1, 0, 0; 0, -1, -1, 1, 1, 0, -1, 0;
  0, -1, 0, 0, 1, 0, 0, -1]

/-- The E₈ Cartan matrix in the basis in which `coxE8` is a product of simple reflections: the Dynkin diagram has the chain
`0 – 2 – 3 – 4 – 5 – 6 – 7` with `1` attached to `3` (arms of length 2, 1, 4 at the branch node 3). -/
def cartanE8 : Matrix (Fin 8) (Fin 8) ℤ := !![2, 0, -1, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0;
  0, -1, -1, 2, -1, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0; 0, 0, 0, 0, 0, -1, 2, -1;
  0, 0, 0, 0, 0, 0, -1, 2]

theorem cartanE8_symm : cartanE8ᵀ = cartanE8 := by decide +kernel

/-- `coxE8` preserves the E₈ form. -/
theorem coxE8_isometry : coxE8ᵀ * cartanE8 * coxE8 = cartanE8 := by decide +kernel

/-- `cartanE8` is unimodular: an explicit integral inverse. -/
def cartanE8Inv : Matrix (Fin 8) (Fin 8) ℤ := !![4, 5, 7, 10, 8, 6, 4, 2; 5, 8, 10, 15, 12, 9, 6, 3; 7, 10, 14, 20, 16, 12, 8, 4;
  10, 15, 20, 30, 24, 18, 12, 6; 8, 12, 16, 24, 20, 15, 10, 5; 6, 9, 12, 18, 15, 12, 8, 4; 4, 6, 8, 12, 10, 8, 6, 3;
  2, 3, 4, 6, 5, 4, 3, 2]

theorem cartanE8_mul_inv : cartanE8 * cartanE8Inv = 1 := by decide +kernel

theorem coxE8_pow_thirty : coxE8 ^ 30 = 1 := by decide +kernel

/-- **The Coxeter number**: `C` has order exactly `30`. -/
theorem coxE8_orderOf : orderOf coxE8 = 30 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) coxE8_pow_thirty ?_
  intro p hp hdvd
  have h30 : (30 : ℕ) = 2 * 3 * 5 := by norm_num
  have : p = 2 ∨ p = 3 ∨ p = 5 := by
    have hp' : p ∣ 2 * 3 * 5 := h30 ▸ hdvd
    rcases (Nat.Prime.dvd_mul hp).1 hp' with h | h
    · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
      · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h
      · right; left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h
    · right; right; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h
  rcases this with rfl | rfl | rfl
  · show coxE8 ^ 15 ≠ 1; decide +kernel
  · show coxE8 ^ 10 ≠ 1; decide +kernel
  · show coxE8 ^ 6 ≠ 1; decide +kernel

/-- `Φ₃₀(C) = 0` with `Φ₃₀ = x⁸ + x⁷ − x⁵ − x⁴ − x³ + x + 1`. -/
theorem coxE8_phi30 :
    coxE8 ^ 8 + coxE8 ^ 7 - coxE8 ^ 5 - coxE8 ^ 4 - coxE8 ^ 3 + coxE8 + 1 = 0 := by decide +kernel

/-! ## The characteristic polynomial is `Φ₃₀` -/

theorem cyclotomic_thirty :
    cyclotomic 30 ℤ = X ^ 8 + X ^ 7 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 := by
  have h := Polynomial.cyclotomic_expand_eq_cyclotomic_mul (p := 5) (n := 6) (by norm_num) (by norm_num) ℤ
  rw [Polynomial.cyclotomic_six] at h
  have h30 : cyclotomic (6 * 5) ℤ = cyclotomic 30 ℤ := rfl
  rw [h30] at h
  have hne : (X ^ 2 - X + 1 : ℤ[X]) ≠ 0 := by
    rw [← Polynomial.cyclotomic_six ℤ]; exact (cyclotomic.monic 6 ℤ).ne_zero
  apply mul_right_cancel₀ hne
  rw [← h]
  simp only [map_add, map_sub, map_pow, expand_X, map_one]
  ring

theorem coxE8_charpoly : coxE8.charpoly = cyclotomic 30 ℤ := by
  have hΦ : aeval (coxE8.map (Int.castRingHom ℚ)) (cyclotomic 30 ℚ) = 0 := by
    have h : cyclotomic 30 ℚ = (X ^ 8 + X ^ 7 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 : ℚ[X]) := by
      have := congrArg (Polynomial.map (Int.castRingHom ℚ)) cyclotomic_thirty
      simpa [Polynomial.map_cyclotomic] using this
    rw [h]
    have hm := congrArg (Int.castRingHom ℚ).mapMatrix coxE8_phi30
    simp only [map_add, map_sub, map_pow, map_one, map_zero, RingHom.mapMatrix_apply] at hm
    simp only [map_add, map_sub, map_pow, aeval_X, map_one]
    exact hm
  have hirr := cyclotomic.irreducible_rat (n := 30) (by norm_num)
  have hmin : cyclotomic 30 ℚ = minpoly ℚ (coxE8.map (Int.castRingHom ℚ)) :=
    minpoly.eq_of_irreducible_of_monic hirr hΦ (cyclotomic.monic 30 ℚ)
  have hdvd : cyclotomic 30 ℚ ∣ (coxE8.map (Int.castRingHom ℚ)).charpoly := by
    rw [hmin]; exact Matrix.minpoly_dvd_charpoly _
  have hdeg : (coxE8.map (Int.castRingHom ℚ)).charpoly.natDegree ≤ (cyclotomic 30 ℚ).natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim, Polynomial.natDegree_cyclotomic, Fintype.card_fin]
    have : Nat.totient 30 = 8 := by decide +kernel
    omega
  have heq := Polynomial.eq_of_monic_of_dvd_of_natDegree_le (cyclotomic.monic 30 ℚ)
    (Matrix.charpoly_monic _) hdvd hdeg
  rw [Matrix.charpoly_map] at heq
  apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
  rw [heq, Polynomial.map_cyclotomic]

/-- **The E₈ exponents are the units mod 30.** The eigenvalues of the Coxeter element are `ζ^m`, `ζ = e^{2πi/30}`, and
`ζ^m` is an eigenvalue iff `m` is coprime to `30`. -/
theorem coxE8_eigenvalue_iff (m : ℕ) :
    (coxE8.charpoly.map (Int.castRingHom ℂ)).IsRoot (Complex.exp (2 * Real.pi * Complex.I / 30) ^ m) ↔ m.Coprime 30 := by
  rw [coxE8_charpoly, Polynomial.map_cyclotomic]
  have hz : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (30 : ℕ))) 30 :=
    Complex.isPrimitiveRoot_exp 30 (by norm_num)
  have hz' : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 30)) 30 := by simpa using hz
  rw [Polynomial.isRoot_cyclotomic_iff, hz'.pow_iff_coprime (by norm_num)]

/-- The exponent set. -/
def e8Exponents : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}

theorem e8Exponents_eq_units : e8Exponents = (Finset.range 30).filter (fun m => Nat.Coprime m 30) := by decide +kernel

theorem e8Exponents_card : e8Exponents.card = Nat.totient 30 ∧ Nat.totient 30 = 8 := by
  refine ⟨?_, by decide +kernel⟩
  rw [Nat.totient_eq_card_coprime]; simp only [e8Exponents_eq_units, Nat.coprime_comm]

/-- `Σ exponents = 120 = rank·h/2` = the number of positive roots of E₈ (`= |2I|`, McKay numerology below). -/
theorem e8Exponents_sum : ∑ m ∈ e8Exponents, m = 120 ∧ 8 * 30 / 2 = 120 := by decide +kernel

/-! ## The golden operator -/

/-- In a ring, if `g⁵ = 1` and `1 + g + g² + g³ + g⁴ = 0` then `t = g + g⁻¹ = g + g⁴` satisfies `t² + t − 1 = 0`. -/
theorem golden_of_cyclotomic_five {R : Type*} [Ring R] (g : R) (h5 : g ^ 5 = 1)
    (hΦ : 1 + g + g ^ 2 + g ^ 3 + g ^ 4 = 0) : (g + g ^ 4) * (g + g ^ 4) + (g + g ^ 4) - 1 = 0 := by
  have h8 : g ^ 8 = g ^ 3 := by
    calc g ^ 8 = g ^ 5 * g ^ 3 := by rw [← pow_add]
      _ = g ^ 3 := by rw [h5, one_mul]
  have : (g + g ^ 4) * (g + g ^ 4) = g ^ 2 + 2 * g ^ 5 + g ^ 8 := by
    noncomm_ring
  rw [this, h8, h5]
  calc g ^ 2 + 2 * 1 + g ^ 3 + (g + g ^ 4) - 1 = 1 + g + g ^ 2 + g ^ 3 + g ^ 4 := by noncomm_ring
    _ = 0 := hΦ

theorem coxE8_pow_six_order_five : (coxE8 ^ 6) ^ 5 = 1 := by decide +kernel
theorem coxE8_pow_six_cyclotomic5 :
    1 + coxE8 ^ 6 + (coxE8 ^ 6) ^ 2 + (coxE8 ^ 6) ^ 3 + (coxE8 ^ 6) ^ 4 = 0 := by decide +kernel
theorem coxE8_pow_six_ne_one : coxE8 ^ 6 ≠ 1 := by decide +kernel

theorem goldE8_eq : goldE8 = coxE8 ^ 6 + coxE8 ^ 24 := by decide +kernel

/-- `goldE8` is `g + g⁻¹` for `g = C⁶` of order 5 (`g⁴ = g⁻¹ = C²⁴`). -/
theorem goldE8_golden_conceptual : goldE8 * goldE8 + goldE8 - 1 = 0 := by
  have h := golden_of_cyclotomic_five (coxE8 ^ 6) coxE8_pow_six_order_five coxE8_pow_six_cyclotomic5
  have h24 : (coxE8 ^ 6) ^ 4 = coxE8 ^ 24 := by rw [← pow_mul]
  rw [h24] at h
  rw [goldE8_eq]; exact h

/-- `goldE8` is self-adjoint for the E₈ form, so `ℤ[X]/(X² + X − 1) ≅ ℤ[φ]` acts on the E₈ lattice by self-adjoint maps. -/
theorem goldE8_selfAdjoint : (cartanE8 * goldE8)ᵀ = cartanE8 * goldE8 := by decide +kernel

theorem goldE8_commutes : coxE8 * goldE8 = goldE8 * coxE8 := by decide +kernel

/-! ## H₄ and primes mod 30 -/

def h4Exponents : Finset ℕ := {1, 11, 19, 29}

/-- The H₄ exponents are the units `m` with `m ≡ ±1 mod 5` (the kernel of `(·/5)`); the other four are `7·H₄`. -/
theorem h4_iff : ∀ m ∈ e8Exponents, (m ∈ h4Exponents ↔ (m % 5 = 1 ∨ m % 5 = 4)) := by decide +kernel
theorem seven_mul_h4 : h4Exponents.image (fun a => (7 * a) % 30) = e8Exponents \ h4Exponents := by decide +kernel

theorem coprime_mod_thirty (n : ℕ) : Nat.Coprime (n % 30) 30 ↔ Nat.Coprime n 30 := by
  rw [Nat.Coprime, Nat.Coprime, Nat.gcd_comm n 30, Nat.gcd_rec 30 n, Nat.gcd_comm]

/-- Every prime `p > 5` lies in an exponent class mod 30. -/
theorem prime_mod_thirty_mem {p : ℕ} (hp : p.Prime) (h5 : 5 < p) : p % 30 ∈ e8Exponents := by
  rw [e8Exponents_eq_units, Finset.mem_filter, Finset.mem_range]
  refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
  rw [coprime_mod_thirty]
  have h2 : ¬ 2 ∣ p := fun h => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h; omega
  have h3 : ¬ 3 ∣ p := fun h => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h; omega
  have h5' : ¬ 5 ∣ p := fun h => by have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 h; omega
  have e : (30 : ℕ) = 2 * 3 * 5 := by norm_num
  rw [e]
  refine Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_ <;>
    exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 ‹_›))

/-- For a prime `p > 5`: `p mod 30` is an H₄ exponent iff `p ≡ ±1 mod 5` iff `5 ∣ p² − 1`. -/
theorem h4_class_iff_five_dvd {p : ℕ} (hp : p.Prime) (h5 : 5 < p) :
    p % 30 ∈ h4Exponents ↔ 5 ∣ p ^ 2 - 1 := by
  have hm := prime_mod_thirty_mem hp h5
  have hp1 : 1 ≤ p := hp.one_lt.le
  have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp1
  have hd : 5 ∣ p ^ 2 - 1 ↔ (p % 5 = 1 ∨ p % 5 = 4) := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have hm' : p ^ 2 % 5 = (p % 5) ^ 2 % 5 := Nat.pow_mod _ _ _
    have hlt : p % 5 < 5 := Nat.mod_lt _ (by norm_num)
    interval_cases hr : p % 5 <;> omega
  rw [hd, h4_iff _ hm]
  have : p % 30 % 5 = p % 5 := Nat.mod_mod_of_dvd _ (by norm_num)
  rw [this]

/-! ## The Cunningham chain `41 → 83 → 167` mod 30 -/

theorem cunningham_residues : 41 % 30 = 11 ∧ 83 % 30 = 23 ∧ 167 % 30 = 17 ∧ 11 ∈ h4Exponents ∧ 23 ∉ h4Exponents ∧
    17 ∉ h4Exponents := by decide +kernel

/-- **A chain starting at `p ≡ 11 mod 30` has length at most 3**: `8p + 7 ≡ 5 mod 30`, divisible by 5. (`41, 83, 167`, and
`2·167 + 1 = 335 = 5·67`.) This is the arithmetic of `30 = 2·3·5`, i.e. of the prime 5, not of E₈. -/
theorem cunningham_terminates {p : ℕ} (h : p % 30 = 11) : 5 ∣ 2 * (2 * (2 * p + 1) + 1) + 1 ∧
    ¬ (2 * (2 * (2 * p + 1) + 1) + 1).Prime := by
  have hd : 5 ∣ 2 * (2 * (2 * p + 1) + 1) + 1 := by omega
  refine ⟨hd, fun hpr => ?_⟩
  have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hpr).1 hd
  omega

theorem chain_335 : 2 * 167 + 1 = 335 ∧ 335 = 5 * 67 := by decide +kernel

/-- The golden polynomial has a root mod 41 but none mod 83 or 167 (kernel). -/
theorem golden_roots_along_chain :
    (∃ t : ZMod 41, t ^ 2 + t - 1 = 0) ∧ ¬ (∃ t : ZMod 83, t ^ 2 + t - 1 = 0) ∧ ¬ (∃ t : ZMod 167, t ^ 2 + t - 1 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨6, by decide⟩
  · decide +kernel
  · decide +kernel

/-! ## Fibonacci ranks along the chain (Frobenius of `ℚ(√5)`)
Source: `new-physics/openai-math/lean/OAI/Bridge/FibonacciFrobenius.lean` (Lean 4.34.1; `fib_pred_golden`: on a golden prime
`p > 5`, `p ∣ F(p − 1)`; `level167`). Kernel-checked here at the three chain primes: golden `41 ∣ F(40)`, inert `83 ∣ F(84)`,
inert `167 ∣ F(168)` with rank of apparition exactly `168 = 167 + 1`. -/

theorem fib_ranks_chain :
    Nat.fib 40 % 41 = 0 ∧ Nat.fib 84 % 83 = 0 ∧ Nat.fib 168 % 167 = 0 ∧
    (∀ d ∈ Nat.divisors 168, d < 168 → Nat.fib d % 167 ≠ 0) := by decide +kernel

/-! ## McKay: marks of the affine diagrams -/

/-- Cartan matrix of a simply-laced graph on `Fin n` given by an edge list. -/
def cartanOfEdges (n : ℕ) (edges : List (ℕ × ℕ)) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i = j then 2 else if ((i : ℕ), (j : ℕ)) ∈ edges ∨ ((j : ℕ), (i : ℕ)) ∈ edges then -1 else 0

def d4Aff : Matrix (Fin 5) (Fin 5) ℤ := cartanOfEdges 5 [(0, 1), (0, 2), (0, 3), (0, 4)]
def d4Marks : Fin 5 → ℤ := ![2, 1, 1, 1, 1]
def e6Aff : Matrix (Fin 7) (Fin 7) ℤ := cartanOfEdges 7 [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6)]
def e6Marks : Fin 7 → ℤ := ![3, 2, 1, 2, 1, 2, 1]
def e7Aff : Matrix (Fin 8) (Fin 8) ℤ := cartanOfEdges 8 [(0, 1), (0, 2), (2, 3), (3, 4), (0, 5), (5, 6), (6, 7)]
def e7Marks : Fin 8 → ℤ := ![4, 2, 3, 2, 1, 3, 2, 1]
def e8Aff : Matrix (Fin 9) (Fin 9) ℤ :=
  cartanOfEdges 9 [(0, 1), (0, 2), (2, 3), (0, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
def e8Marks : Fin 9 → ℤ := ![6, 3, 4, 2, 5, 4, 3, 2, 1]

theorem mckay_marks :
    d4Aff *ᵥ d4Marks = 0 ∧ ∑ i, d4Marks i ^ 2 = 8 ∧
    e6Aff *ᵥ e6Marks = 0 ∧ ∑ i, e6Marks i ^ 2 = 24 ∧
    e7Aff *ᵥ e7Marks = 0 ∧ ∑ i, e7Marks i ^ 2 = 48 ∧
    e8Aff *ᵥ e8Marks = 0 ∧ ∑ i, e8Marks i ^ 2 = 120 := by decide +kernel

/-- The marks are the dimensions of the irreducible representations of `Q₈, 2T, 2O, 2I` (McKay's theorem, cited); here
only the numerology is checked: `|2I| = 120 = Σ exponents of E₈ = #positive roots of E₈`. -/
theorem mckay_120_is_exponent_sum : ∑ i, e8Marks i ^ 2 = ∑ m ∈ e8Exponents, (m : ℤ) := by decide +kernel

end RH.Connect.E8Arithmetic
