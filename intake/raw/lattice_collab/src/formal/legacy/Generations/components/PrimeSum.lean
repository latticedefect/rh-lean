import Mathlib

/-!
# The phase-speed budget of the Euler primes grows like `√X`

* `sum_log_div_sqrt_le`: `Σ_{p ≤ X prime} log p / √p ≤ 2 log 4 · √X`, by discrete partial
  summation against Chebyshev's bound `θ(N) ≤ N log 4`.
* `primeRateSum_le`: `Σ_{p ≤ X prime} log p / (√p - 1) ≤ 2 (2 + √2) log 4 · √X`, since
  `√p / (√p - 1) ≤ 2 + √2` for every prime `p ≥ 2`.
-/

open Real

namespace Generations

/-- `Σ_{p ≤ X prime} log p / (√p - 1)`: the total phase-speed budget of the Euler primes up to `X`. -/
noncomputable def primeRateSum (X : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, Real.log p / (√(p : ℝ) - 1)

/-- Discrete Chebyshev theta: `Σ_{p ≤ N prime} log p`. -/
noncomputable def ps_T (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log p

/-- `Σ_{p ≤ N prime} log p / √p`. -/
noncomputable def ps_F (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log p / √(p : ℝ)

lemma ps_T_nonneg (N : ℕ) : 0 ≤ ps_T N := by
  unfold ps_T
  refine Finset.sum_nonneg fun p hp => Real.log_nonneg ?_
  have h1 : 1 ≤ p := (Finset.mem_filter.1 hp).2.one_lt.le
  exact_mod_cast h1

/-- Chebyshev's bound for the discrete theta. -/
lemma ps_T_le (N : ℕ) : ps_T N ≤ Real.log 4 * N := by
  have h := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at h
  have hT : ps_T N = Real.log (primorial N) := by
    unfold ps_T primorial
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    have hp0 : p ≠ 0 := (Finset.mem_filter.1 hp).2.ne_zero
    exact_mod_cast hp0
  rw [hT]
  exact h

lemma ps_T_succ (N : ℕ) :
    ps_T (N + 1) = ps_T N + (if (N + 1).Prime then Real.log ((N + 1 : ℕ) : ℝ) else 0) := by
  unfold ps_T
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ]

lemma ps_F_succ (N : ℕ) :
    ps_F (N + 1) = ps_F N +
      (if (N + 1).Prime then Real.log ((N + 1 : ℕ) : ℝ) / √((N + 1 : ℕ) : ℝ) else 0) := by
  unfold ps_F
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ]

/-- The partial-summation step inequality: `T/s - T/t ≤ L (t - s)` when `0 ≤ T ≤ L s²`, `s ≤ t`. -/
lemma ps_key (T L s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) (hT0 : 0 ≤ T)
    (hT : T ≤ L * s ^ 2) (hL : 0 ≤ L) : T / s - T / t ≤ L * (t - s) := by
  rcases eq_or_lt_of_le hs with h | h
  · subst h
    have hT' : T = 0 := by
      have : L * (0 : ℝ) ^ 2 = 0 := by ring
      linarith
    subst hT'
    simp only [div_zero, zero_div, sub_zero]
    exact mul_nonneg hL ht.le
  · rw [div_sub_div _ _ h.ne' ht.ne', div_le_iff₀ (mul_pos h ht)]
    nlinarith [mul_le_mul_of_nonneg_right hT (sub_nonneg.2 hst),
      mul_le_mul_of_nonneg_left hst (mul_nonneg (mul_nonneg hL h.le) (sub_nonneg.2 hst))]

lemma ps_div_le (T L s : ℝ) (hs : 0 ≤ s) (hT : T ≤ L * s ^ 2) : T / s ≤ L * s := by
  rcases eq_or_lt_of_le hs with h | h
  · subst h
    simp
  · rw [div_le_iff₀ h]
    nlinarith [hT]

/-- Discrete partial summation: `F N ≤ T N / √N + log 4 · √N`. -/
lemma ps_F_le (N : ℕ) : ps_F N ≤ ps_T N / √(N : ℝ) + Real.log 4 * √(N : ℝ) := by
  induction N with
  | zero =>
    simp [ps_F, ps_T, Finset.sum_filter, Nat.not_prime_zero]
  | succ n ih =>
    rw [ps_F_succ, ps_T_succ]
    set a : ℝ := (if (n + 1).Prime then Real.log ((n + 1 : ℕ) : ℝ) else 0) with ha
    have hdiv : (if (n + 1).Prime then Real.log ((n + 1 : ℕ) : ℝ) / √((n + 1 : ℕ) : ℝ) else 0)
        = a / √((n + 1 : ℕ) : ℝ) := by
      rw [ha]
      split_ifs <;> simp
    rw [hdiv]
    have hL : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hTn : ps_T n ≤ Real.log 4 * √(n : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      exact ps_T_le n
    have hle : √(n : ℝ) ≤ √((n + 1 : ℕ) : ℝ) := by
      apply Real.sqrt_le_sqrt
      exact_mod_cast Nat.le_succ n
    have hpos : 0 < √((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    have key := ps_key (ps_T n) (Real.log 4) (√(n : ℝ)) (√((n + 1 : ℕ) : ℝ))
      (Real.sqrt_nonneg _) hle hpos (ps_T_nonneg n) hTn hL
    rw [add_div]
    nlinarith [ih, key]

theorem sum_log_div_sqrt_le (X : ℕ) :
    ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, Real.log p / √(p : ℝ) ≤
      2 * Real.log 4 * √(X : ℝ) := by
  have h1 := ps_F_le X
  have hTX : ps_T X ≤ Real.log 4 * √(X : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    exact ps_T_le X
  have h2 := ps_div_le (ps_T X) (Real.log 4) (√(X : ℝ)) (Real.sqrt_nonneg _) hTX
  have hF : ps_F X =
      ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, Real.log p / √(p : ℝ) := rfl
  rw [← hF]
  linarith

lemma ps_one_lt_sqrt_two : (1 : ℝ) < √2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

/-- For a prime `p`, `log p / (√p - 1) ≤ (2 + √2) · log p / √p`. -/
lemma ps_term_le (p : ℕ) (hp : p.Prime) :
    Real.log p / (√(p : ℝ) - 1) ≤ (2 + √2) * (Real.log p / √(p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hs2 : √2 ≤ √(p : ℝ) := Real.sqrt_le_sqrt hp2
  have h21 := ps_one_lt_sqrt_two
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hs1 : 0 < √(p : ℝ) - 1 := by linarith
  have hs0 : 0 < √(p : ℝ) := by linarith
  have key : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have key2 : Real.log p * (√2 * √2) = Real.log p * 2 := by rw [key]
  have h1s2 : 0 ≤ 1 + √2 := by linarith
  rw [mul_div_assoc', div_le_div_iff₀ hs1 hs0]
  nlinarith [mul_nonneg (mul_nonneg hl h1s2) (sub_nonneg.2 hs2), key2]

theorem primeRateSum_le (X : ℕ) : primeRateSum X ≤ 2 * (2 + √2) * Real.log 4 * √(X : ℝ) := by
  unfold primeRateSum
  calc ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, Real.log p / (√(p : ℝ) - 1)
      ≤ ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, (2 + √2) * (Real.log p / √(p : ℝ)) :=
        Finset.sum_le_sum fun p hp => ps_term_le p (Finset.mem_filter.1 hp).2
    _ = (2 + √2) * ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, Real.log p / √(p : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ (2 + √2) * (2 * Real.log 4 * √(X : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_log_div_sqrt_le X) (by positivity)
    _ = 2 * (2 + √2) * Real.log 4 * √(X : ℝ) := by ring

end Generations

