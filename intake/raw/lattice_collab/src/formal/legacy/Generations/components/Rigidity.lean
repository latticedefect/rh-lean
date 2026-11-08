import Mathlib

/-!
# Rigidity: the primes as the Möbius inverse of the exact lattice, piece by piece (V73)

The prime error `E(x) = ψ(x) − x` is tied to the integers by one exact law and is recovered from it by one
exact inversion. Each piece below is unconditional.

* `sum_Icc_div_sum`: double counting on the hyperbola `k·m ≤ N`.
* `log_factorial_eq_sum_vonMangoldt`: `log N! = Σ_{d ≤ N} ⌊N/d⌋ Λ(d)` (unique factorization).
* **`chebyshev_conservation`**: `Σ_{k ≤ N} ψ(⌊N/k⌋) = log N!`.
* **`payback_identity`** (real `x ≥ 0`): `Σ_{k ≤ x} (ψ(⌊x/k⌋) − x/k) = log ⌊x⌋! − x·H_{⌊x⌋}`. The lattice fixes the
  sum of the prime errors over all the scales `x/k`.
* **`payback_residual_eq`, `payback_residual_bounds`**: at an integer `N ≥ 1`,
  `log N! − N·H_N + (1+γ)N = ½ log(2N) + log stirlingSeq(N) − N·(H_N − log N − γ)`, which lies strictly between
  `½ log(2N) + ½ log π − 1` and `½ log(2N) + 1 − ½ log 2`.
* **`payback_law`**: for real `x ≥ 1`, `|Σ_{k ≤ x} (ψ(⌊x/k⌋) − x/k) + (1+γ)x| ≤ log(x+1) + 3`. The integers pin the
  scale-sum of the prime errors to within a logarithm.
* **`moebius_scale_inversion`**: a function summed over the scales `x/k` is recovered by Möbius over the same scales.
* **`prime_error_moebius`**: `ψ(⌊x⌋) − x = Σ_{k ≤ x} μ(k)·G(x/k)` with `G(y) = log ⌊y⌋! − y·H_{⌊y⌋}`.
* **`prime_error_pieces`**: `ψ(⌊x⌋) − x = −(1+γ)·x·Σ_{k≤x} μ(k)/k + Σ_{k ≤ K} μ(k) r(x/k) + Σ_{K < k ≤ x} μ(k) r(x/k)`
  for every cut `K`: the density piece, the fine-lattice piece, the coarse-lattice piece. Here `r(y) = G(y) + (1+γ)y`.
* **`abs_latticeResidual_le`**: `|r(y)| ≤ log(y+1) + 3` for `y ≥ 1`.
* **`fine_piece_le`**: the fine piece is at most `K·(log(x+1) + 3)`. With `K = ⌊√x⌋` it is `O(√x log x)`
  unconditionally, so the fine lattice never carries more than square-root size.
* **`latticeResidual_block_one`, `first_block_piece`**: on the first coarse block (floor value 1, `k ∈ (x/2, x]`) the
  residual is exactly `γ·x/k`, so that block equals `γ·x·Σ_{x/2<k≤x} μ(k)/k`: it pays back `γ` of the density at its
  own scales.
-/

open Finset

namespace Generations

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Chebyshev's function on the lattice: `ψ(N) = Σ_{1 ≤ n ≤ N} Λ(n)`. -/
noncomputable def psiLat (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, Λ n

/-- Harmonic numbers as real sums: `H_N = Σ_{1 ≤ i ≤ N} 1/i`. -/
noncomputable def harmR (N : ℕ) : ℝ := ∑ i ∈ Icc 1 N, (1 : ℝ) / i

/-- The payback function of the lattice: `G(y) = log ⌊y⌋! − y·H_{⌊y⌋}`. -/
noncomputable def latticeG (y : ℝ) : ℝ := Real.log ((⌊y⌋₊).factorial : ℝ) - y * harmR ⌊y⌋₊

/-- The lattice residual: `r(y) = G(y) + (1+γ) y`. -/
noncomputable def latticeResidual (y : ℝ) : ℝ := latticeG y + (1 + Real.eulerMascheroniConstant) * y

/-! ### Double counting and the conservation law -/

lemma sum_Icc_div_sum (N : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / k), f m = ∑ m ∈ Icc 1 N, ((N / m : ℕ) : ℝ) * f m := by
  rw [Finset.sum_comm' (t' := Icc 1 N) (s' := fun m => Icc 1 (N / m))]
  · refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    congr 2
  · intro k m
    simp only [Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, -⟩, hm1, hm⟩
      have hmk : m * k ≤ N := (Nat.le_div_iff_mul_le hk1).mp hm
      exact ⟨⟨hk1, (Nat.le_div_iff_mul_le hm1).mpr (by linarith [mul_comm m k])⟩, hm1, by nlinarith⟩
    · rintro ⟨⟨hk1, hk⟩, hm1, -⟩
      have hkm : k * m ≤ N := (Nat.le_div_iff_mul_le hm1).mp hk
      exact ⟨⟨hk1, by nlinarith⟩, hm1, (Nat.le_div_iff_mul_le hk1).mpr (by linarith [mul_comm m k])⟩

lemma log_factorial_eq_sum_log (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ n ∈ Icc 1 N, Real.log n := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), ih,
      Finset.sum_Icc_succ_top (by omega)]
    ring

lemma card_Icc_filter_dvd (N d : ℕ) : ((Icc 1 N).filter (fun n => d ∣ n)).card = N / d := by
  have h : Icc 1 N = Ioc 0 N := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [h, Nat.Ioc_filter_dvd_card_eq_div]

/-- `log N! = Σ_{d ≤ N} ⌊N/d⌋ Λ(d)`: every `log n` is the sum of `Λ` over the divisors of `n`. -/
lemma log_factorial_eq_sum_vonMangoldt (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ d ∈ Icc 1 N, ((N / d : ℕ) : ℝ) * Λ d := by
  rw [log_factorial_eq_sum_log]
  have h1 : ∀ n ∈ Icc 1 N, Real.log n = ∑ d ∈ n.divisors, Λ d := fun n _ => vonMangoldt_sum.symm
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm' (t' := Icc 1 N) (s' := fun d => (Icc 1 N).filter (fun n => d ∣ n))]
  · refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.sum_const, card_Icc_filter_dvd, nsmul_eq_mul]
  · intro n d
    simp only [Finset.mem_Icc, Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, hd, -⟩
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      exact ⟨⟨⟨hn1, hnN⟩, hd⟩, hd0, le_trans (Nat.le_of_dvd (by omega) hd) hnN⟩
    · rintro ⟨⟨⟨hn1, hnN⟩, hd⟩, -, -⟩
      exact ⟨⟨hn1, hnN⟩, hd, by omega⟩

/-- **Chebyshev's conservation law on the lattice**: `Σ_{k ≤ N} ψ(⌊N/k⌋) = log N!`. -/
theorem chebyshev_conservation (N : ℕ) :
    ∑ k ∈ Icc 1 N, psiLat (N / k) = Real.log (N.factorial : ℝ) := by
  unfold psiLat
  rw [sum_Icc_div_sum N (fun m => Λ m), log_factorial_eq_sum_vonMangoldt]

/-- **The payback identity**: the prime errors over all scales `x/k` sum to the lattice quantity
`log ⌊x⌋! − x·H_{⌊x⌋}`. -/
theorem payback_identity (x : ℝ) :
    ∑ k ∈ Icc 1 ⌊x⌋₊, (psiLat ⌊x / k⌋₊ - x / k) = latticeG x := by
  have hfl : ∀ k : ℕ, ⌊x / k⌋₊ = ⌊x⌋₊ / k := fun k => Nat.floor_div_natCast x k
  rw [Finset.sum_sub_distrib]
  simp_rw [hfl]
  rw [chebyshev_conservation]
  unfold latticeG harmR
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

/-! ### The payback residual at an integer: Stirling and Euler–Mascheroni -/

lemma harmR_eq_harmonic (N : ℕ) : harmR N = (harmonic N : ℝ) := by
  unfold harmR
  rw [harmonic_eq_sum_Icc]
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [one_div]

/-- `log N! − N·H_N + (1+γ)N = ½ log(2N) + log stirlingSeq(N) − N·(H_N − log N − γ)`. -/
theorem payback_residual_eq (N : ℕ) :
    Real.log (N.factorial : ℝ) - N * harmR N + (1 + Real.eulerMascheroniConstant) * N =
      1 / 2 * Real.log (2 * N) + Real.log (Stirling.stirlingSeq N) -
        N * (harmR N - Real.log N - Real.eulerMascheroniConstant) := by
  have h := Stirling.log_stirlingSeq_formula N
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0; simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Real.log_div hN'.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

lemma log_stirlingSeq_ge {N : ℕ} (hN : N ≠ 0) :
    1 / 2 * Real.log Real.pi ≤ Real.log (Stirling.stirlingSeq N) := by
  have h := Stirling.sqrt_pi_le_stirlingSeq hN
  have hpos : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have := Real.log_le_log hpos h
  rwa [Real.log_sqrt Real.pi_pos.le, div_eq_inv_mul, ← one_div] at this

lemma log_stirlingSeq_le {N : ℕ} (hN : N ≠ 0) :
    Real.log (Stirling.stirlingSeq N) ≤ 1 - 1 / 2 * Real.log 2 := by
  have hanti := Stirling.stirlingSeq'_antitone (Nat.zero_le (N - 1))
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add] at hanti
  have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hN)
  rw [hN1, Stirling.stirlingSeq_one] at hanti
  have hpos : 0 < Stirling.stirlingSeq N :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr Real.pi_pos) (Stirling.sqrt_pi_le_stirlingSeq hN)
  have := Real.log_le_log hpos hanti
  rw [Real.log_div (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
    Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at this
  linarith

/-- `0 < H_N − log N − γ < 1/N` (`N ≥ 1`). -/
lemma harmR_sub_log_sub_gamma_bounds {N : ℕ} (hN : N ≠ 0) :
    0 < harmR N - Real.log N - Real.eulerMascheroniConstant ∧
      (N : ℝ) * (harmR N - Real.log N - Real.eulerMascheroniConstant) < 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h1 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' N
  have h2 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant N
  simp only [Real.eulerMascheroniSeq', Real.eulerMascheroniSeq, hN, if_false] at h1 h2
  rw [← harmR_eq_harmonic] at h1 h2
  refine ⟨by linarith, ?_⟩
  have hlog : Real.log (N + 1) - Real.log N ≤ 1 / N := by
    rw [← Real.log_div (by positivity) hN'.ne']
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (N + 1) / N by positivity)
    have e : ((N : ℝ) + 1) / N - 1 = 1 / N := by field_simp; ring
    linarith
  have : harmR N - Real.log N - Real.eulerMascheroniConstant < 1 / N := by linarith
  calc (N : ℝ) * (harmR N - Real.log N - Real.eulerMascheroniConstant) < N * (1 / N) :=
        mul_lt_mul_of_pos_left this hN'
    _ = 1 := by field_simp

/-- **The payback residual is pinned**: for `N ≥ 1`,
`½ log(2N) + ½ log π − 1 < log N! − N·H_N + (1+γ)N < ½ log(2N) + 1 − ½ log 2`. -/
theorem payback_residual_bounds {N : ℕ} (hN : N ≠ 0) :
    1 / 2 * Real.log (2 * N) + 1 / 2 * Real.log Real.pi - 1 <
        Real.log (N.factorial : ℝ) - N * harmR N + (1 + Real.eulerMascheroniConstant) * N ∧
      Real.log (N.factorial : ℝ) - N * harmR N + (1 + Real.eulerMascheroniConstant) * N <
        1 / 2 * Real.log (2 * N) + 1 - 1 / 2 * Real.log 2 := by
  rw [payback_residual_eq]
  have hs1 := log_stirlingSeq_ge hN
  have hs2 := log_stirlingSeq_le hN
  obtain ⟨hb1, hb2⟩ := harmR_sub_log_sub_gamma_bounds hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hpos : 0 < (N : ℝ) * (harmR N - Real.log N - Real.eulerMascheroniConstant) := mul_pos hN' hb1
  constructor <;> linarith

/-! ### The residual between the lattice points -/

/-- **The lattice residual is logarithmic**: `|r(y)| ≤ log(y+1) + 3` for `y ≥ 1`. -/
theorem abs_latticeResidual_le {y : ℝ} (hy : 1 ≤ y) :
    |latticeResidual y| ≤ Real.log (y + 1) + 3 := by
  set n := ⌊y⌋₊ with hn
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast hy)
  have hn0 : n ≠ 0 := by omega
  have hny : (n : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hyn : y < n + 1 := Nat.lt_floor_add_one y
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  -- r(y) = ρ_n − θ·σ_n with θ = y − n ∈ [0, 1)
  have hr : latticeResidual y =
      (Real.log (n.factorial : ℝ) - n * harmR n + (1 + Real.eulerMascheroniConstant) * n) -
        (y - n) * (harmR n - 1 - Real.eulerMascheroniConstant) := by
    unfold latticeResidual latticeG; rw [← hn]; ring
  obtain ⟨hρ1, hρ2⟩ := payback_residual_bounds hn0
  -- σ_n = H_n − 1 − γ lies in (log n − 1, log(n+1) − 1)
  have h1 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  have h2 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  simp only [Real.eulerMascheroniSeq', Real.eulerMascheroniSeq, hn0, if_false] at h1 h2
  rw [← harmR_eq_harmonic] at h1 h2
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hlogn1 : Real.log (n + 1) ≤ Real.log (y + 1) := Real.log_le_log (by positivity) (by linarith)
  have hlogn_le : Real.log n ≤ Real.log (n + 1) := Real.log_le_log hnpos (by linarith)
  have hlog2n : Real.log (2 * n) = Real.log 2 + Real.log n := Real.log_mul (by norm_num) hnpos.ne'
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogpi : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hθ0 : 0 ≤ y - n := by linarith
  have hθ1 : y - n < 1 := by linarith
  rw [hr, abs_le]
  constructor
  · -- lower: −θσ ≥ −θ(log(n+1) − 1) ≥ −log(n+1)
    have hσ : harmR n - 1 - Real.eulerMascheroniConstant < Real.log (n + 1) - 1 := by linarith
    have : (y - n) * (harmR n - 1 - Real.eulerMascheroniConstant) ≤ Real.log (n + 1) := by
      have hlogn1' : 0 ≤ Real.log (n + 1) := le_trans hlogn hlogn_le
      nlinarith
    nlinarith
  · -- upper: −θσ ≤ θ(1 − log n) ≤ 1
    have hσ : Real.log n - 1 < harmR n - 1 - Real.eulerMascheroniConstant := by linarith
    have : -((y - n) * (harmR n - 1 - Real.eulerMascheroniConstant)) ≤ 1 := by nlinarith
    nlinarith

/-- **The payback law**: the integers pin the sum of the prime errors over all scales `x/k` to `−(1+γ)x`, within
`log(x+1) + 3`. -/
theorem payback_law {x : ℝ} (hx : 1 ≤ x) :
    |∑ k ∈ Icc 1 ⌊x⌋₊, (psiLat ⌊x / k⌋₊ - x / k) + (1 + Real.eulerMascheroniConstant) * x| ≤
      Real.log (x + 1) + 3 := by
  rw [payback_identity]
  exact abs_latticeResidual_le hx

/-! ### Möbius over the scales -/

lemma sum_Icc_filter_dvd_eq {d : ℕ} (hd : 0 < d) (N : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ (Icc 1 N).filter (fun n => d ∣ n), f n = ∑ m ∈ Icc 1 (N / d), f (d * m) := by
  symm
  refine Finset.sum_nbij' (fun m => d * m) (fun n => n / d) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    have hm' := Finset.mem_Icc.mp hm
    have h2 := (Nat.le_div_iff_mul_le hd).mp hm'.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right d m⟩
    · nlinarith
    · linarith [mul_comm m d]
  · intro n hn
    have hn' := Finset.mem_filter.mp hn
    obtain ⟨m, rfl⟩ := hn'.2
    have hI := Finset.mem_Icc.mp hn'.1
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · show 1 ≤ d * m / d
      rw [Nat.mul_div_cancel_left m hd]
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp at hI
      · exact h0
    · show d * m / d ≤ N / d
      exact Nat.div_le_div_right hI.2
  · intro m _; exact Nat.mul_div_cancel_left m hd
  · intro n hn
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
  · intro m _; rfl

/-- **Möbius inversion over the scales `x/k`**: if `F` is summed over the scales `(x/k)/j`, Möbius over the
scales `x/k` gives back `F(x)`. -/
theorem moebius_scale_inversion (F : ℝ → ℝ) {x : ℝ} (hx : 1 ≤ x) :
    ∑ k ∈ Icc 1 ⌊x⌋₊, (μ k : ℝ) * ∑ j ∈ Icc 1 ⌊x / k⌋₊, F (x / k / j) = F x := by
  set N := ⌊x⌋₊ with hN
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hfl : ∀ k : ℕ, ⌊x / k⌋₊ = N / k := fun k => Nat.floor_div_natCast x k
  -- inner sum over the multiples of k
  have hin : ∀ k ∈ Icc 1 N, ∑ j ∈ Icc 1 ⌊x / k⌋₊, F (x / k / j) =
      ∑ n ∈ (Icc 1 N).filter (fun n => k ∣ n), F (x / n) := by
    intro k hk
    have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
    rw [hfl, sum_Icc_filter_dvd_eq hk0 N (fun n => F (x / n))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Nat.cast_mul, div_div]
  rw [Finset.sum_congr rfl (fun k hk => by rw [hin k hk])]
  simp_rw [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hcol : ∀ n ∈ Icc 1 N, ∑ k ∈ Icc 1 N, (if k ∣ n then (μ k : ℝ) * F (x / n) else 0) =
      if n = 1 then F x else 0 := by
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    have hdiv : (Icc 1 N).filter (fun k => k ∣ n) = n.divisors := by
      ext k
      rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨-, h⟩; exact ⟨h, by omega⟩
      · rintro ⟨h, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), le_trans (Nat.le_of_dvd (by omega) h) hn'.2⟩, h⟩
    rw [← Finset.sum_filter, hdiv, ← Finset.sum_mul]
    have h := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
    simp only [coe_mul_zeta_apply] at h
    have h' : ∑ k ∈ n.divisors, (μ k : ℝ) = if n = 1 then 1 else 0 := by
      rw [ArithmeticFunction.one_apply] at h
      exact_mod_cast h
    rw [h']
    split_ifs with h1
    · subst h1; simp
    · simp
  rw [Finset.sum_congr rfl hcol, Finset.sum_ite_eq' (Icc 1 N) 1 (fun _ => F x)]
  simp [Finset.mem_Icc, hN1]

/-- **The prime error is the Möbius transform of the lattice payback function**:
`ψ(⌊x⌋) − x = Σ_{k ≤ x} μ(k)·G(x/k)`. -/
theorem prime_error_moebius {x : ℝ} (hx : 1 ≤ x) :
    psiLat ⌊x⌋₊ - x = ∑ k ∈ Icc 1 ⌊x⌋₊, (μ k : ℝ) * latticeG (x / k) := by
  have h := moebius_scale_inversion (fun y => psiLat ⌊y⌋₊ - y) hx
  beta_reduce at h
  rw [← h]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  rw [payback_identity]

/-- **The three pieces of the prime error**, for every cut `K`:
`ψ(⌊x⌋) − x = −(1+γ)·x·Σ_{k≤x} μ(k)/k + Σ_{k ≤ K} μ(k) r(x/k) + Σ_{K < k ≤ x} μ(k) r(x/k)`
(density piece, fine-lattice piece, coarse-lattice piece). -/
theorem prime_error_pieces {x : ℝ} (hx : 1 ≤ x) (K : ℕ) :
    psiLat ⌊x⌋₊ - x =
      -(1 + Real.eulerMascheroniConstant) * x * ∑ k ∈ Icc 1 ⌊x⌋₊, (μ k : ℝ) / k +
        ∑ k ∈ (Icc 1 ⌊x⌋₊).filter (fun k => k ≤ K), (μ k : ℝ) * latticeResidual (x / k) +
          ∑ k ∈ (Icc 1 ⌊x⌋₊).filter (fun k => ¬ k ≤ K), (μ k : ℝ) * latticeResidual (x / k) := by
  rw [add_assoc, Finset.sum_filter_add_sum_filter_not, prime_error_moebius hx, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold latticeResidual
  ring

/-- **The fine-lattice piece is small, unconditionally**: `|Σ_{k ≤ K} μ(k) r(x/k)| ≤ K·(log(x+1) + 3)`. -/
theorem fine_piece_le {x : ℝ} (hx : 1 ≤ x) (K : ℕ) :
    |∑ k ∈ (Icc 1 ⌊x⌋₊).filter (fun k => k ≤ K), (μ k : ℝ) * latticeResidual (x / k)| ≤
      K * (Real.log (x + 1) + 3) := by
  have hterm : ∀ k ∈ (Icc 1 ⌊x⌋₊).filter (fun k => k ≤ K),
      |(μ k : ℝ) * latticeResidual (x / k)| ≤ Real.log (x + 1) + 3 := by
    intro k hk
    have hk' := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk'.1
    have hkx : (k : ℝ) ≤ x := le_trans (by exact_mod_cast hk'.2) (Nat.floor_le (by linarith))
    have hy : 1 ≤ x / k := (one_le_div hk0).mpr hkx
    have hμ : |(μ k : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    have hr := abs_latticeResidual_le hy
    have hlog : Real.log (x / k + 1) ≤ Real.log (x + 1) :=
      Real.log_le_log (by positivity) (by linarith [div_le_self (by linarith : (0 : ℝ) ≤ x) (show (1 : ℝ) ≤ k by exact_mod_cast hk'.1)])
    rw [abs_mul]
    calc |(μ k : ℝ)| * |latticeResidual (x / k)| ≤ 1 * (Real.log (x / k + 1) + 3) :=
          mul_le_mul hμ hr (abs_nonneg _) (by norm_num)
      _ ≤ Real.log (x + 1) + 3 := by linarith
  have hcard : ((Icc 1 ⌊x⌋₊).filter (fun k => k ≤ K)).card ≤ K := by
    calc ((Icc 1 ⌊x⌋₊).filter (fun k => k ≤ K)).card ≤ (Icc 1 K).card := by
          apply Finset.card_le_card
          intro k hk
          have hk' := Finset.mem_filter.mp hk
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk'.1).1, hk'.2⟩
      _ = K := by simp
  have hpos : 0 ≤ Real.log (x + 1) + 3 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ x + 1 by linarith); linarith
  calc |∑ k ∈ (Icc 1 ⌊x⌋₊).filter (fun k => k ≤ K), (μ k : ℝ) * latticeResidual (x / k)|
      ≤ ∑ k ∈ (Icc 1 ⌊x⌋₊).filter (fun k => k ≤ K), |(μ k : ℝ) * latticeResidual (x / k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ (Icc 1 ⌊x⌋₊).filter (fun k => k ≤ K), (Real.log (x + 1) + 3) := Finset.sum_le_sum hterm
    _ = ((Icc 1 ⌊x⌋₊).filter (fun k => k ≤ K)).card * (Real.log (x + 1) + 3) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ K * (Real.log (x + 1) + 3) := by
        apply mul_le_mul_of_nonneg_right _ hpos
        exact_mod_cast hcard

/-! ### The first coarse block: the floor value 1 -/

/-- On the first lattice block `1 ≤ y < 2` the residual is exactly `γ·y`. -/
theorem latticeResidual_block_one {y : ℝ} (h1 : 1 ≤ y) (h2 : y < 2) :
    latticeResidual y = Real.eulerMascheroniConstant * y := by
  have hfl : ⌊y⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]; norm_num; exact ⟨h1, h2⟩
  unfold latticeResidual latticeG harmR
  rw [hfl]
  simp
  ring

/-- **The first coarse block pays back `γ` of the density at its own scales**: the `k ∈ (x/2, x]` part of the
lattice pieces equals `γ·x·Σ_{x/2 < k ≤ x} μ(k)/k`. -/
theorem first_block_piece {x : ℝ} (hx : 1 ≤ x) :
    ∑ k ∈ (Icc 1 ⌊x⌋₊).filter (fun k : ℕ => x / 2 < (k : ℝ)), (μ k : ℝ) * latticeResidual (x / k) =
      Real.eulerMascheroniConstant * x * ∑ k ∈ (Icc 1 ⌊x⌋₊).filter (fun k : ℕ => x / 2 < (k : ℝ)), (μ k : ℝ) / k := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' := Finset.mem_filter.mp hk
  have hkI := Finset.mem_Icc.mp hk'.1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hkI.1
  have hkx : (k : ℝ) ≤ x := le_trans (by exact_mod_cast hkI.2) (Nat.floor_le (by linarith))
  have h1 : 1 ≤ x / k := (one_le_div hk0).mpr hkx
  have h2 : x / k < 2 := by rw [div_lt_iff₀ hk0]; linarith [hk'.2]
  rw [latticeResidual_block_one h1 h2]
  field_simp

end Generations
