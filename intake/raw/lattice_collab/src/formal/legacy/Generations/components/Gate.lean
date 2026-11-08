import Mathlib

open Real Finset

namespace Generations

/-!
# The gate as a transcendence statement (2026-10-29 (42))

The prime part of the gate (G) is the anchor magnetization of the prime clocks,
`magnet N t = Σ_{p ≤ N} (log p/√p) cos(t log p)`.

* `magnet_eq_W_sub_two_sineMass`: `magnet = W − 2·sineMass`, where `W = Σ log p/√p` (full alignment) and
  `sineMass = Σ (log p/√p) sin²(t log p/2)`. **`magnet_le_iff_sineMass_ge`**: the budget `magnet ≤ B` holds iff the sine
  floor `sineMass ≥ (W − B)/2` holds. The gate is a lower bound on how close the numbers `t log p/2π` can sit to
  integers simultaneously (weighted): a transcendence-measure statement about the logarithms of the primes.
* `abel_majorize` (Abel summation): if `f ≥ 0` is antitone and the partial sums of `a` are dominated by those of `b`, then
  `Σ a f ≤ Σ b f`.
* `theta_le`: `Σ_{p ≤ n} log p ≤ n log 4` (Chebyshev, from Mathlib's `primorial_le_4_pow`).
* `sum_inv_sqrt_le`: `Σ_{n ≤ N} 1/√(max n 1) ≤ 2√N + 1`.
* **`chebyshev_sqrt`**: `W = Σ_{p ≤ N} log p/√p ≤ log 4·(2√N + 1)`.
* **`qal_trivial_range`**: if `log 4·(2√N + 1) ≤ B` then `magnet N t ≤ B` at every height `t`. With `B = ½ log t`, the
  first `≈ (log t)²/(16 log² 4)` prime clocks can never break the budget, even perfectly aligned.
-/

/-- The primes up to `N`. -/
def primesUpTo (N : ℕ) : Finset ℕ := (range (N + 1)).filter Nat.Prime

/-- Gate weight `log p/√p`. -/
noncomputable def gw (p : ℕ) : ℝ := Real.log p / √(p : ℝ)

/-- Full alignment `W = Σ_{p ≤ N} log p/√p`. -/
noncomputable def fullW (N : ℕ) : ℝ := ∑ p ∈ primesUpTo N, gw p

/-- The anchor magnetization of the prime clocks at height `t`. -/
noncomputable def magnet (N : ℕ) (t : ℝ) : ℝ := ∑ p ∈ primesUpTo N, gw p * Real.cos (t * Real.log p)

/-- The sine mass: weighted squared half-clock sines. -/
noncomputable def sineMass (N : ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ primesUpTo N, gw p * Real.sin (t * Real.log p / 2) ^ 2

-- `cos_eq_one_sub_two_sin_sq_half` is reused from `Echo.lean`.

/-- **`magnet = W − 2·sineMass`.** -/
theorem magnet_eq_W_sub_two_sineMass (N : ℕ) (t : ℝ) : magnet N t = fullW N - 2 * sineMass N t := by
  unfold magnet fullW sineMass
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [cos_eq_one_sub_two_sin_sq_half]; ring

/-- **The gate is a sine floor:** `magnet ≤ B ⇔ sineMass ≥ (W − B)/2`. -/
theorem magnet_le_iff_sineMass_ge (N : ℕ) (t B : ℝ) :
    magnet N t ≤ B ↔ (fullW N - B) / 2 ≤ sineMass N t := by
  rw [magnet_eq_W_sub_two_sineMass]; constructor <;> intro h <;> linarith

/-- **Abel majorization.** If `f ≥ 0` is antitone and every partial sum of `a` is at most the matching partial sum of
`b`, then `Σ a·f ≤ Σ b·f`. -/
theorem abel_majorize (a b f : ℕ → ℝ) (n : ℕ) (hf : Antitone f) (hf0 : ∀ i, 0 ≤ f i)
    (hab : ∀ m ≤ n, ∑ i ∈ range m, a i ≤ ∑ i ∈ range m, b i) :
    ∑ i ∈ range n, a i * f i ≤ ∑ i ∈ range n, b i * f i := by
  have key : ∑ i ∈ range n, f i • (a i - b i) ≤ 0 := by
    rw [sum_range_by_parts]
    have hD : ∀ m ≤ n, ∑ i ∈ range m, (a i - b i) ≤ 0 := by
      intro m hm; rw [sum_sub_distrib]; linarith [hab m hm]
    have h1 : f (n - 1) • ∑ i ∈ range n, (a i - b i) ≤ 0 :=
      smul_nonpos_of_nonneg_of_nonpos (hf0 _) (hD n le_rfl)
    have h2 : 0 ≤ ∑ i ∈ range (n - 1), (f (i + 1) - f i) • ∑ j ∈ range (i + 1), (a j - b j) := by
      apply sum_nonneg; intro i hi
      have hi' : i + 1 ≤ n := by simp at hi; omega
      exact smul_nonneg_of_nonpos_of_nonpos (by linarith [hf (Nat.le_succ i)]) (hD _ hi')
    linarith
  have : ∑ i ∈ range n, (a i * f i - b i * f i) ≤ 0 := by
    calc ∑ i ∈ range n, (a i * f i - b i * f i) = ∑ i ∈ range n, f i • (a i - b i) := by
          refine sum_congr rfl fun i _ => ?_; rw [smul_eq_mul]; ring
      _ ≤ 0 := key
  rw [sum_sub_distrib] at this; linarith

/-- **Chebyshev:** `Σ_{p ≤ n} log p ≤ n log 4`. -/
theorem theta_le (n : ℕ) : ∑ p ∈ primesUpTo n, Real.log p ≤ n * Real.log 4 := by
  have hpos : ∀ p ∈ primesUpTo n, (p : ℝ) ≠ 0 := by
    intro p hp; simp [primesUpTo] at hp; exact_mod_cast hp.2.ne_zero
  rw [← Real.log_prod hpos]
  have hprod : (∏ p ∈ primesUpTo n, (p : ℝ)) = (primorial n : ℝ) := by
    simp [primorial, primesUpTo]
  rw [hprod, ← Real.log_pow]
  apply Real.log_le_log
  · exact_mod_cast primorial_pos n
  · exact_mod_cast primorial_le_4_pow n

/-- `Σ_{n ≤ N} 1/√(max n 1) ≤ 2√N + 1`. -/
theorem sum_inv_sqrt_le (N : ℕ) :
    ∑ n ∈ range (N + 1), 1 / √(max (n : ℝ) 1) ≤ 2 * √(N : ℝ) + 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have hN : (1 : ℝ) ≤ (N : ℝ) + 1 := by have := (Nat.cast_nonneg (α := ℝ) N); linarith
    have hmax : max ((N + 1 : ℕ) : ℝ) 1 = (N : ℝ) + 1 := by push_cast; exact max_eq_left hN
    rw [hmax]
    have hs : 0 < √((N : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
    have hs0 : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
    have hle : √(N : ℝ) ≤ √((N : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have hsq : √((N : ℝ) + 1) ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt (by linarith)
    have hsq0 : √(N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
    -- 1/√(N+1) ≤ 2(√(N+1) − √N)
    have step : 1 / √((N : ℝ) + 1) ≤ 2 * (√((N : ℝ) + 1) - √(N : ℝ)) := by
      rw [div_le_iff₀ hs]
      nlinarith [mul_nonneg hs0 hs.le]
    push_cast
    linarith

/-- **Chebyshev in the gate weights:** `W = Σ_{p ≤ N} log p/√p ≤ log 4·(2√N + 1)`. -/
theorem chebyshev_sqrt (N : ℕ) : fullW N ≤ Real.log 4 * (2 * √(N : ℝ) + 1) := by
  set a : ℕ → ℝ := fun n => if Nat.Prime n then Real.log n else 0
  set f : ℕ → ℝ := fun n => 1 / √(max (n : ℝ) 1)
  have hf : Antitone f := by
    intro i j hij
    simp only [f]
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos (le_max_right _ _)))
    exact Real.sqrt_le_sqrt (max_le_max (by exact_mod_cast hij) le_rfl)
  have hf0 : ∀ i, 0 ≤ f i := fun i => by simp only [f]; positivity
  have hpart : ∀ m ≤ N + 1, ∑ i ∈ range m, a i ≤ ∑ i ∈ range m, (fun _ => Real.log 4) i := by
    intro m _
    simp only [sum_const, card_range, nsmul_eq_mul]
    have : ∑ i ∈ range m, a i = ∑ p ∈ (range m).filter Nat.Prime, Real.log p := by
      simp only [a]; rw [sum_filter]
    rw [this]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have h := theta_le (m - 1)
      have hrange : primesUpTo (m - 1) = (range m).filter Nat.Prime := by
        simp only [primesUpTo]; congr 1; congr 1; omega
      rw [hrange] at h
      have : ((m - 1 : ℕ) : ℝ) ≤ m := by
        have := Nat.sub_le m 1; exact_mod_cast this
      nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
  have hmaj := abel_majorize a (fun _ => Real.log 4) f (N + 1) hf hf0 hpart
  have hW : fullW N = ∑ i ∈ range (N + 1), a i * f i := by
    simp only [fullW, primesUpTo, gw, a, f]
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    split_ifs with hp
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hp.one_lt.le
      rw [max_eq_left h1]; ring
    · simp
  rw [hW]
  calc ∑ i ∈ range (N + 1), a i * f i ≤ ∑ i ∈ range (N + 1), Real.log 4 * f i := hmaj
    _ = Real.log 4 * ∑ i ∈ range (N + 1), f i := by rw [mul_sum]
    _ ≤ Real.log 4 * (2 * √(N : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (sum_inv_sqrt_le N) (Real.log_nonneg (by norm_num))

/-- **The trivial range of the gate.** If `log 4·(2√N + 1) ≤ B`, the prime clocks up to `N` can never lean past `B`,
at any height. -/
theorem qal_trivial_range (N : ℕ) (t B : ℝ) (hB : Real.log 4 * (2 * √(N : ℝ) + 1) ≤ B) :
    magnet N t ≤ B := by
  have hw : ∀ p ∈ primesUpTo N, 0 ≤ gw p := fun p _ => by
    unfold gw; apply div_nonneg (Real.log_natCast_nonneg p) (Real.sqrt_nonneg _)
  have : magnet N t ≤ fullW N := by
    unfold magnet fullW
    apply sum_le_sum; intro p hp
    nlinarith [hw p hp, Real.cos_le_one (t * Real.log p)]
  linarith [chebyshev_sqrt N]

end Generations
