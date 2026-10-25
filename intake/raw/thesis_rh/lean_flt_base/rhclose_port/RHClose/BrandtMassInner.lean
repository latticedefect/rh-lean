import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Field.GeomSum

/-!
# BrandtMassInner -- the mass inner product on Hecke indices

Under the Eichler trace formula the mass part of a Brandt trace product is
`(p−1)/12 · massInner m n` with

`massInner m n = ∑_{d ∣ gcd(m,n), m·n/d² a square} d`.

This file proves its number theory: the diagonal `massInner n n = σ₁(n)`, the
one-prime form `massInner (q^a) (q^b) = ∑_{i ≤ min a b} q^i` if `a ≡ b (mod 2)`
and `0` otherwise, and the orthogonality of the Plancherel elements
`V_a = T_{q^a} − T_{q^{a−2}}`: `⟨V_a, T_{q^b}⟩ = 0` for `b + 2 ≤ a`, with
`⟨V_a, V_a⟩ = q^{a−1} + q^a`.
-/

namespace RHClose.BrandtMassInner

open scoped BigOperators ArithmeticFunction.sigma

/-- The mass inner product of two Hecke indices. -/
def massInner (m n : ℕ) : ℕ :=
  ∑ d ∈ (Nat.gcd m n).divisors, if IsSquare (m * n / d ^ 2) then d else 0

/-- **Diagonal.** `massInner n n = σ₁(n)`. -/
theorem massInner_self (n : ℕ) : massInner n n = ArithmeticFunction.sigma 1 n := by
  unfold massInner
  rw [Nat.gcd_self, ArithmeticFunction.sigma_one_apply]
  apply Finset.sum_congr rfl
  intro d hd
  have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  obtain ⟨k, hk⟩ := hdvd
  have hnn : n * n / d ^ 2 = k * k := by
    have h1 : n * n = d ^ 2 * (k * k) := by rw [hk]; ring
    rw [h1, Nat.mul_div_cancel_left _ (pow_pos hd0 2)]
  rw [hnn, if_pos ⟨k, rfl⟩]

/-- **One prime.** -/
theorem massInner_primePow {q : ℕ} (hq : q.Prime) (a b : ℕ) :
    massInner (q ^ a) (q ^ b) =
      if a % 2 = b % 2 then ∑ i ∈ Finset.range (min a b + 1), q ^ i else 0 := by
  have hsq : ∀ k : ℕ, IsSquare (q ^ k) ↔ Even k := by
    intro k
    constructor
    · rintro ⟨r, hr⟩
      have hqk0 : q ^ k ≠ 0 := pow_ne_zero k hq.pos.ne'
      have hr0 : r ≠ 0 := by
        intro h
        exact hqk0 (by rw [hr, h])
      have hfact : (q ^ k).factorization = r.factorization + r.factorization := by
        rw [hr]; exact Nat.factorization_mul hr0 hr0
      have hfact2 : (q ^ k).factorization q = k := by
        rw [hq.factorization_pow]; exact Finsupp.single_eq_same
      have hcomb : (q ^ k).factorization q = r.factorization q + r.factorization q := by
        rw [hfact, Finsupp.add_apply]
      exact ⟨r.factorization q, hfact2.symm.trans hcomb⟩
    · rintro ⟨m, rfl⟩
      exact ⟨q ^ m, pow_add q m m⟩
  have hgcd : Nat.gcd (q ^ a) (q ^ b) = q ^ min a b := by
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab]; exact Nat.gcd_eq_left (pow_dvd_pow q hab)
    · rw [min_eq_right hab]; exact Nat.gcd_eq_right (pow_dvd_pow q hab)
  have hexp : ∀ i, i ≤ min a b → q ^ a * q ^ b / (q ^ i) ^ 2 = q ^ (a + b - 2 * i) := by
    intro i hile
    have hi2 : 2 * i ≤ a + b := by
      have h := le_min_iff.mp hile
      omega
    have h1 : q ^ a * q ^ b = q ^ (a + b) := (pow_add q a b).symm
    have h2 : (q ^ i) ^ 2 = q ^ (2 * i) := by rw [← pow_mul, mul_comm]
    rw [h1, h2, Nat.pow_div hi2 hq.pos]
  have hiff : ∀ i ∈ Finset.range (min a b + 1),
      IsSquare (q ^ a * q ^ b / (q ^ i) ^ 2) ↔ a % 2 = b % 2 := by
    intro i himem
    rw [Finset.mem_range] at himem
    have hile : i ≤ min a b := by omega
    have hi2 : 2 * i ≤ a + b := by
      have h := le_min_iff.mp hile
      omega
    rw [hexp i hile, hsq, Nat.even_iff]
    omega
  unfold massInner
  rw [hgcd, Nat.divisors_prime_pow hq, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hterm : ∀ i ∈ Finset.range (min a b + 1),
      (if IsSquare (q ^ a * q ^ b / (q ^ i) ^ 2) then q ^ i else (0 : ℕ)) =
      (if a % 2 = b % 2 then q ^ i else 0) := by
    intro i hi
    by_cases h : a % 2 = b % 2
    · rw [if_pos h, if_pos ((hiff i hi).mpr h)]
    · rw [if_neg h, if_neg (fun hc => h ((hiff i hi).mp hc))]
  rw [Finset.sum_congr rfl hterm]
  by_cases hab2 : a % 2 = b % 2 <;> simp [hab2]

/-- **Plancherel orthogonality.**  For `b + 2 ≤ a`,
`massInner (q^a) (q^b) = massInner (q^(a−2)) (q^b)`, i.e. `⟨V_a, T_{q^b}⟩ = 0`. -/
theorem massInner_plancherel_orthogonal {q : ℕ} (hq : q.Prime) {a b : ℕ} (hab : b + 2 ≤ a) :
    massInner (q ^ a) (q ^ b) = massInner (q ^ (a - 2)) (q ^ b) := by
  rw [massInner_primePow hq, massInner_primePow hq]
  have hmin1 : min a b = b := by omega
  have hmin2 : min (a - 2) b = b := by omega
  rw [hmin1, hmin2]
  by_cases h : a % 2 = b % 2
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

/-- **Plancherel norm.**  For `2 ≤ a`,
`⟨V_a, V_a⟩ = massInner (q^a)(q^a) − 2 massInner (q^a)(q^(a−2)) + massInner (q^(a−2))(q^(a−2))
= q^(a−1) + q^a`. -/
theorem massInner_plancherel_norm {q : ℕ} (hq : q.Prime) {a : ℕ} (ha : 2 ≤ a) :
    (massInner (q ^ a) (q ^ a) : ℤ) - 2 * massInner (q ^ a) (q ^ (a - 2)) +
        massInner (q ^ (a - 2)) (q ^ (a - 2)) = q ^ (a - 1) + q ^ a := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 2 := ⟨a - 2, by omega⟩
  have hsub : c + 2 - 2 = c := by omega
  have hsub1 : c + 2 - 1 = c + 1 := by omega
  rw [hsub, hsub1]
  have h1 : massInner (q ^ (c + 2)) (q ^ (c + 2)) = ∑ i ∈ Finset.range (c + 2 + 1), q ^ i := by
    rw [massInner_primePow hq, min_self, if_pos rfl]
  have h2 : massInner (q ^ (c + 2)) (q ^ c) = ∑ i ∈ Finset.range (c + 1), q ^ i := by
    have hmin : min (c + 2) c = c := by omega
    have hpar : (c + 2) % 2 = c % 2 := by omega
    rw [massInner_primePow hq, hmin, if_pos hpar]
  have h3 : massInner (q ^ c) (q ^ c) = ∑ i ∈ Finset.range (c + 1), q ^ i := by
    rw [massInner_primePow hq, min_self, if_pos rfl]
  rw [h1, h2, h3]
  have hstep : ∑ i ∈ Finset.range (c + 2 + 1), q ^ i =
      (∑ i ∈ Finset.range (c + 1), q ^ i) + q ^ (c + 1) + q ^ (c + 2) := by
    have e1 : c + 2 + 1 = c + 1 + 1 + 1 := by omega
    have e2 : c + 1 + 1 = c + 2 := by omega
    rw [e1, Finset.sum_range_succ, Finset.sum_range_succ, e2]
  rw [hstep]
  push_cast
  ring

#print axioms massInner_self
#print axioms massInner_primePow
#print axioms massInner_plancherel_orthogonal
#print axioms massInner_plancherel_norm

end RHClose.BrandtMassInner
