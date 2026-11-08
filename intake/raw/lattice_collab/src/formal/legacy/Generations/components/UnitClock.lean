import Mathlib

namespace Generations

/-!
# The unit clock prime test (2026-10-28 (38))

Run a clock `ω` in `ℤ[√3]/n` (Mathlib's `LucasLehmer.X n`). `unit_clock_certificate`: if `ω^N = 1` for some `N ≥ n`
and `ω^{N/q} − 1` is invertible for every prime `q ∣ N`, then `n` is prime. `xReduce` is the reduction
`ℤ[√3]/n → ℤ[√3]/r`. `unit_clock_seven` (non-vacuity) proves 7 prime with the light unit `2 + √3`.
Lucas–Lehmer is the case `n = 2^p − 1`, `N = 2^p`, `ω = 2 + √3` (Mathlib `lucas_lehmer_sufficiency`).
-/

open LucasLehmer

/-- Reduction `ℤ[√3]/n → ℤ[√3]/r` for `r ∣ n`, componentwise. -/
def xReduce {n r : ℕ} (h : r ∣ n) : X n →+* X r where
  toFun x := (ZMod.castHom h (ZMod r) x.1, ZMod.castHom h (ZMod r) x.2)
  map_one' := by
    apply X.ext <;> simp only [X.one_fst, X.one_snd, map_one, map_zero]
  map_mul' x y := by
    apply X.ext
    · simp only [X.mul_fst, map_add, map_mul, map_ofNat]
    · simp only [X.mul_snd, map_add, map_mul]
  map_zero' := by
    apply X.ext <;> simp
  map_add' x y := by
    apply X.ext <;> simp only [X.add_fst, X.add_snd, map_add]

/-- **The unit clock certificate.** Run a clock `ω` in `ℤ[√3]/n`. If it closes after `N ≥ n` ticks (`ω^N = 1`) and
does not close early at any `N/q` (`ω^{N/q} − 1` is invertible for every prime `q ∣ N`), then `n` is prime.
Reason: modulo the least prime factor `r` the clock still has period exactly `N`, but `ℤ[√3]/r` has fewer than `r²`
units, so `N < r²`; a composite `n` has `r² ≤ n ≤ N`. Lucas–Lehmer is the case `n = 2^p − 1`, `N = 2^p`, `ω = 2 + √3`. -/
theorem unit_clock_certificate {n N : ℕ} (hn : 2 ≤ n) (hN : n ≤ N) (ω : X n)
    (h1 : ω ^ N = 1) (h2 : ∀ q, q.Prime → q ∣ N → IsUnit (ω ^ (N / q) - 1)) : n.Prime := by
  by_contra hnp
  have hrp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hrn : n.minFac ∣ n := Nat.minFac_dvd n
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  set r := n.minFac with hr
  haveI : NeZero r := ⟨hrp.ne_zero⟩
  haveI : Fact (1 < r) := ⟨hrp.one_lt⟩
  let f := xReduce hrn
  have hN0 : 0 < N := by omega
  have g1 : (f ω) ^ N = 1 := by rw [← map_pow, h1, map_one]
  have g2 : ∀ q, q.Prime → q ∣ N → (f ω) ^ (N / q) ≠ 1 := by
    intro q hq hqN heq
    have hu := (h2 q hq hqN).map f
    rw [map_sub, map_pow, heq, map_one, sub_self, isUnit_zero_iff] at hu
    have h01 := congrArg Prod.fst hu
    simp [X.one_fst] at h01
  have hord : orderOf (f ω) = N := orderOf_eq_of_pow_and_pow_div_prime hN0 g1 g2
  obtain ⟨u, hu⟩ := IsUnit.of_pow_eq_one g1 (by omega)
  have hdvd : orderOf u ∣ Fintype.card (X r)ˣ := orderOf_dvd_card
  rw [← orderOf_units, hu, hord] at hdvd
  have hlt := X.card_units_lt (q := r) hrp.one_lt
  have := Nat.le_of_dvd Fintype.card_pos hdvd
  omega

/-- **Non-vacuity: the light clock certifies 7.** `ω = 2 + √3` in `ℤ[√3]/7` has `ω⁸ = 1` and `ω⁴ − 1 = −2` invertible
(inverse `3`), so `unit_clock_certificate` proves `7` prime (`7 = 2³ − 1`: Lucas–Lehmer). -/
theorem unit_clock_seven : Nat.Prime 7 := by
  refine unit_clock_certificate (n := 7) (N := 8) (by norm_num) (by norm_num) X.ω (by decide) ?_
  intro q hq hdvd
  have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
    (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 3 from hdvd))
  subst hq2
  exact IsUnit.of_mul_eq_one (show X 7 from (3, 0)) (by decide)

end Generations
