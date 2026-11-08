import Mathlib

/-!
# The pinning convolution (V63)

The one missing inequality is a bound on `W(x) = Σ_{n ≤ x} (Λ(n) - 1)/√n` (`riemannHypothesis_of_twisted_bound` at
height `0`). Convolving the prime excess with the integer lattice gives a pure lattice quantity:

* `pinning_convolution`: `Σ_{n ≤ N} log n · n^{-s} = Σ_{d ≤ N} Λ(d) d^{-s} Z_s(N/d)`, `Z_s(y) = Σ_{m ≤ y} m^{-s}`.
* `divisor_convolution`: `Σ_{n ≤ N} τ(n) n^{-s} = Σ_{d ≤ N} d^{-s} Z_s(N/d)`.
* `excess_convolution`: `Σ_{d ≤ N} (Λ(d) - 1) d^{-s} Z_s(N/d) = Σ_{n ≤ N} (log n - τ(n)) n^{-s}`: the primes' excess over
  the integers, seen through the lattice, is log-minus-divisor-count on the lattice.

Reading (V63): in transform space the convolution multiplies by `ζ` itself, so it is blind exactly at the zeros of `ζ`.
Lattice pinning cannot bound the zero-modes of `W`; the missing law needs something beyond the lattice.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace Generations

/-- `n ↦ Λ(n) n^{-s}`. -/
noncomputable def twistedVM (s : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => (vonMangoldt n : ℂ) * (n : ℂ) ^ (-s), by simp⟩

/-- `n ↦ n^{-s}` for `n ≥ 1`. -/
noncomputable def twistedOne (s : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else (n : ℂ) ^ (-s), by simp⟩

lemma twistedVM_apply (s : ℂ) (n : ℕ) : twistedVM s n = (vonMangoldt n : ℂ) * (n : ℂ) ^ (-s) := rfl

lemma twistedOne_apply_pos (s : ℂ) {n : ℕ} (hn : n ≠ 0) : twistedOne s n = (n : ℂ) ^ (-s) := by
  simp [twistedOne, hn]

lemma cpow_div_mul {n a : ℕ} (ha : a ∣ n) (s : ℂ) :
    (a : ℂ) ^ (-s) * ((n / a : ℕ) : ℂ) ^ (-s) = (n : ℂ) ^ (-s) := by
  rw [← Complex.natCast_mul_natCast_cpow, ← Nat.cast_mul, Nat.mul_div_cancel' ha]

lemma twisted_mul_apply (s : ℂ) {n : ℕ} (hn : 0 < n) :
    (twistedVM s * twistedOne s) n = (Real.log n : ℂ) * (n : ℂ) ^ (-s) := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => twistedVM s a * twistedOne s b)]
  have h : ∀ a ∈ n.divisors, twistedVM s a * twistedOne s (n / a) = (vonMangoldt a : ℂ) * (n : ℂ) ^ (-s) := by
    intro a ha
    have hdiv : a ∣ n := Nat.dvd_of_mem_divisors ha
    have ha0 : 0 < a := Nat.pos_of_mem_divisors ha
    have hq : n / a ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hdiv) ha0).ne'
    rw [twistedVM_apply, twistedOne_apply_pos s hq, mul_assoc, cpow_div_mul hdiv]
  rw [sum_congr rfl h, ← sum_mul]
  congr 1
  rw [← vonMangoldt_sum]
  push_cast
  rfl

lemma one_mul_twisted_apply (s : ℂ) {n : ℕ} (hn : 0 < n) :
    (twistedOne s * twistedOne s) n = (σ 0 n : ℂ) * (n : ℂ) ^ (-s) := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => twistedOne s a * twistedOne s b)]
  have h : ∀ a ∈ n.divisors, twistedOne s a * twistedOne s (n / a) = (n : ℂ) ^ (-s) := by
    intro a ha
    have hdiv : a ∣ n := Nat.dvd_of_mem_divisors ha
    have ha0 : 0 < a := Nat.pos_of_mem_divisors ha
    have hq : n / a ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hdiv) ha0).ne'
    rw [twistedOne_apply_pos s ha0.ne', twistedOne_apply_pos s hq, cpow_div_mul hdiv]
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul, sigma_zero_apply]

/-- **The pinning convolution.** `Σ_{n ≤ N} log n · n^{-s} = Σ_{d ≤ N} Λ(d) d^{-s} Σ_{m ≤ N/d} m^{-s}`. -/
theorem pinning_convolution (s : ℂ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (Real.log n : ℂ) * (n : ℂ) ^ (-s) =
      ∑ d ∈ Ioc 0 N, (vonMangoldt d : ℂ) * (d : ℂ) ^ (-s) * ∑ m ∈ Ioc 0 (N / d), (m : ℂ) ^ (-s) := by
  have h := sum_Ioc_mul_eq_sum_sum (twistedVM s) (twistedOne s) N
  rw [sum_congr rfl (fun n hn => (twisted_mul_apply s (mem_Ioc.mp hn).1).symm), h]
  refine sum_congr rfl (fun d _ => ?_)
  rw [twistedVM_apply]
  congr 1
  exact sum_congr rfl (fun m hm => twistedOne_apply_pos s (mem_Ioc.mp hm).1.ne')

/-- **The divisor convolution.** `Σ_{n ≤ N} τ(n) n^{-s} = Σ_{d ≤ N} d^{-s} Σ_{m ≤ N/d} m^{-s}`. -/
theorem divisor_convolution (s : ℂ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (σ 0 n : ℂ) * (n : ℂ) ^ (-s) =
      ∑ d ∈ Ioc 0 N, (d : ℂ) ^ (-s) * ∑ m ∈ Ioc 0 (N / d), (m : ℂ) ^ (-s) := by
  have h := sum_Ioc_mul_eq_sum_sum (twistedOne s) (twistedOne s) N
  rw [sum_congr rfl (fun n hn => (one_mul_twisted_apply s (mem_Ioc.mp hn).1).symm), h]
  refine sum_congr rfl (fun d hd => ?_)
  rw [twistedOne_apply_pos s (mem_Ioc.mp hd).1.ne']
  congr 1
  exact sum_congr rfl (fun m hm => twistedOne_apply_pos s (mem_Ioc.mp hm).1.ne')

/-- **The excess convolution.** The primes' excess over the integers, convolved with the lattice, is a pure
lattice quantity: `Σ_{d ≤ N} (Λ(d) - 1) d^{-s} Z_s(N/d) = Σ_{n ≤ N} (log n - τ(n)) n^{-s}`. -/
theorem excess_convolution (s : ℂ) (N : ℕ) :
    ∑ d ∈ Ioc 0 N, ((vonMangoldt d : ℂ) - 1) * (d : ℂ) ^ (-s) * ∑ m ∈ Ioc 0 (N / d), (m : ℂ) ^ (-s) =
      ∑ n ∈ Ioc 0 N, ((Real.log n : ℂ) - (σ 0 n : ℂ)) * (n : ℂ) ^ (-s) := by
  simp only [sub_mul, sum_sub_distrib, one_mul]
  rw [pinning_convolution, divisor_convolution]

end Generations
