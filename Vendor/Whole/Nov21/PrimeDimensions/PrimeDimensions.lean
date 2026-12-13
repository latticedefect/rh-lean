import Mathlib

/-!
# PrimeDimensions: more primes, more dimensions

Tom, 2026-11-21: "more prime more dimesions".

On the torus of angles (`dag/viewer/new.html`), each prime is one angle: a cusp form of a level is a point
`(θ_p)_p`, and a zero `½ + iγ` of `ζ` is the point `(γ log p)_p` (the record's `RH.KerrModeMap.hecke_eq_cos`). Here, in Lean:
the directions are independent, so adding a prime adds a dimension, and `ζ`'s line closes in none of them.

* `factorization_prod_prime_pow`: the factorization of `∏_{p ∈ S} p^{k p}` over distinct primes reads off `k`.
* `log_primes_independent`: `Σ_{p ∈ S} c_p log p = 0` with integers `c_p` forces every `c_p = 0` (unique factorization).
* `angles_independent`: for `t ≠ 0` the angles `t log p` of distinct primes are independent over `ℤ`.
* `line_never_closes`: if `t log p ∈ 2πℤ` for two distinct primes then `t = 0`: the line `t ↦ (t log p)_p` returns to the origin
  of no torus of two or more primes.

On the proof path: why the torus of the angles needs one dimension per prime, and why `ζ`'s zeros on it are one line through
the origin that never closes (the Euler product as a function of independent angles, `θ_p = t log p` on the line).
-/

set_option autoImplicit false

namespace RH.PrimeDimensions

open Finset

/-- The factorization of a product of powers of distinct primes reads off the exponents. -/
theorem factorization_prod_prime_pow (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (k : ℕ → ℕ) (q : ℕ) (hq : q ∈ S) :
    (∏ p ∈ S, p ^ k p).factorization q = k q := by
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hS p hp).ne_zero), Finset.sum_apply',
    Finset.sum_eq_single q]
  · rw [(hS q hq).factorization_pow, Finsupp.single_eq_same]
  · intro p hp hpq
    rw [(hS p hp).factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hpq)]
  · intro h; exact absurd hq h

/-- **The logarithms of distinct primes are independent over `ℤ`.** -/
theorem log_primes_independent (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (c : ℕ → ℤ)
    (h : ∑ p ∈ S, (c p : ℝ) * Real.log p = 0) : ∀ p ∈ S, c p = 0 := by
  set P : ℕ := ∏ p ∈ S, p ^ (c p).toNat
  set Q : ℕ := ∏ p ∈ S, p ^ (-c p).toNat
  have hP0 : (0 : ℝ) < P := by
    have : 0 < P := Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _
    exact_mod_cast this
  have hQ0 : (0 : ℝ) < Q := by
    have : 0 < Q := Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _
    exact_mod_cast this
  have hlogP : Real.log P = ∑ p ∈ S, ((c p).toNat : ℝ) * Real.log p := by
    simp only [P]; push_cast
    rw [Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (hS p hp).ne_zero))]
    exact Finset.sum_congr rfl fun p _ => Real.log_pow _ _
  have hlogQ : Real.log Q = ∑ p ∈ S, ((-c p).toNat : ℝ) * Real.log p := by
    simp only [Q]; push_cast
    rw [Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (hS p hp).ne_zero))]
    exact Finset.sum_congr rfl fun p _ => Real.log_pow _ _
  have hsplit : ∀ p, (c p : ℝ) = ((c p).toNat : ℝ) - ((-c p).toNat : ℝ) := by
    intro p
    have := Int.toNat_sub_toNat_neg (c p)
    exact_mod_cast this.symm
  have hPQ : Real.log P = Real.log Q := by
    rw [hlogP, hlogQ]
    have : ∑ p ∈ S, (c p : ℝ) * Real.log p = ∑ p ∈ S, ((c p).toNat : ℝ) * Real.log p -
        ∑ p ∈ S, ((-c p).toNat : ℝ) * Real.log p := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun p _ => by rw [hsplit p]; ring
    linarith
  have hPQn : P = Q := by
    have := Real.log_injOn_pos (Set.mem_Ioi.mpr hP0) (Set.mem_Ioi.mpr hQ0) hPQ
    exact_mod_cast this
  intro q hq
  have e1 := factorization_prod_prime_pow S hS (fun p => (c p).toNat) q hq
  have e2 := factorization_prod_prime_pow S hS (fun p => (-c p).toNat) q hq
  have : (c q).toNat = (-c q).toNat := by
    rw [← e1, ← e2]; exact congrArg (fun n => n.factorization q) hPQn
  omega

/-- **The angles of a zero at distinct primes are independent.** For `t ≠ 0`, `Σ_p c_p (t log p) = 0` forces every `c_p = 0`. -/
theorem angles_independent (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {t : ℝ} (ht : t ≠ 0) (c : ℕ → ℤ)
    (h : ∑ p ∈ S, (c p : ℝ) * (t * Real.log p) = 0) : ∀ p ∈ S, c p = 0 := by
  refine log_primes_independent S hS c ?_
  have : t * ∑ p ∈ S, (c p : ℝ) * Real.log p = 0 := by
    rw [Finset.mul_sum, ← h]; exact Finset.sum_congr rfl fun p _ => by ring
  exact (mul_eq_zero.mp this).resolve_left ht

/-- **`ζ`'s line closes in no torus of two primes.** If `t log p` and `t log q` are both multiples of `2π` for distinct primes
`p ≠ q`, then `t = 0`. -/
theorem line_never_closes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {t : ℝ} {m n : ℤ}
    (hm : t * Real.log p = 2 * Real.pi * m) (hn : t * Real.log q = 2 * Real.pi * n) : t = 0 := by
  by_contra ht
  -- n log p − m log q = 0, by the two relations
  have hrel : ((n : ℤ) : ℝ) * Real.log p + ((-m : ℤ) : ℝ) * Real.log q = 0 := by
    have h1 : t * (n * Real.log p - m * Real.log q) = 0 := by
      have : t * (n * Real.log p - m * Real.log q) = n * (t * Real.log p) - m * (t * Real.log q) := by ring
      rw [this, hm, hn]; ring
    have h2 := (mul_eq_zero.mp h1).resolve_left ht
    push_cast; linarith
  have hS : ∀ r ∈ ({p, q} : Finset ℕ), r.Prime := by
    intro r hr
    rcases Finset.mem_insert.mp hr with h | h
    · exact h ▸ hp
    · exact (Finset.mem_singleton.mp h) ▸ hq
  have hind := log_primes_independent {p, q} hS
    (fun r => if r = p then n else if r = q then -m else 0) (by
      rw [Finset.sum_pair hpq]; simp [Ne.symm hpq]; push_cast at hrel ⊢; linarith)
  have hn0 : n = 0 := by simpa using hind p (by simp)
  have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hm0 : m = 0 := by
    have := hind q (by simp); simp [Ne.symm hpq] at this; exact this
  rw [hm0] at hm
  have h0 : t * Real.log p = 0 := by rw [hm]; push_cast; ring
  exact ht ((mul_eq_zero.mp h0).resolve_right hlog.ne')

end RH.PrimeDimensions
