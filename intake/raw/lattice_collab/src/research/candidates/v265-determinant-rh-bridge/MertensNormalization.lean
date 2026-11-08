import Mathlib

/-!
# V265 Step 0: the Mertens normalization, unconditional and Mathlib-only

For every `N : ℕ`,
`|Σ_{1 ≤ n ≤ N} (Λ(n) − 1)/n| ≤ log 4 + 4` (so also `≤ log 4 + 6`, the paper value).

Proof route (V265 DERIVATION.md, Step 0):
* `log N! = Σ_{d ≤ N} ⌊N/d⌋ Λ(d)` (unique factorization, `ArithmeticFunction.vonMangoldt_sum`);
* `0 ≤ N Σ_{d ≤ N} Λ(d)/d − log N! ≤ ψ(N) ≤ (log 4 + 4) N` (`Chebyshev.psi_le_const_mul_self`);
* `N log N − N ≤ log N! ≤ N log N` (`Nat.factorial_le_pow`, `Real.pow_div_factorial_le_exp`);
* `log (N+1) ≤ H_N ≤ 1 + log N` (`log_add_one_le_harmonic`, `harmonic_le_one_add_log`).

The three lemmas `log_factorial_eq_sum_log`, `card_Icc_filter_dvd` and
`log_factorial_eq_sum_vonMangoldt` are adapted (renamespaced, otherwise the same proofs) from
`formal/legacy/Generations/components/Rigidity.lean`
(sha256 d9701f603408131be31418f01d710d141ef52d1a573fb8223b8604a61fe4320c, lines 68-74,
77-80 and 83-98).
The legacy `Generations` module is not imported.
-/

open Finset

namespace DesertTargetAudit.V265

open ArithmeticFunction

/-- Adapted from Rigidity.lean:68-74 (`Generations.log_factorial_eq_sum_log`). -/
lemma log_factorial_eq_sum_log (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ n ∈ Icc 1 N, Real.log n := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), ih,
      Finset.sum_Icc_succ_top (by omega)]
    ring

/-- Adapted from Rigidity.lean:77-80 (`Generations.card_Icc_filter_dvd`). -/
lemma card_Icc_filter_dvd (N d : ℕ) : ((Icc 1 N).filter (fun n => d ∣ n)).card = N / d := by
  have h : Icc 1 N = Ioc 0 N := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [h, Nat.Ioc_filter_dvd_card_eq_div]

/-- `log N! = Σ_{d ≤ N} ⌊N/d⌋ Λ(d)`. Adapted from Rigidity.lean:83-98
(`Generations.log_factorial_eq_sum_vonMangoldt`). -/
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

/-- `N Σ_{d ≤ N} Λ(d)/d − log N! = Σ_{d ≤ N} Λ(d) (N/d − ⌊N/d⌋)`. -/
lemma mul_sum_div_sub_log_factorial (N : ℕ) :
    (N : ℝ) * ∑ d ∈ Icc 1 N, Λ d / d - Real.log (N.factorial : ℝ) =
      ∑ d ∈ Icc 1 N, Λ d * ((N : ℝ) / d - ((N / d : ℕ) : ℝ)) := by
  rw [log_factorial_eq_sum_vonMangoldt, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

/-- The fractional part `N/d − ⌊N/d⌋` lies in `[0, 1)`. -/
lemma natCast_div_bounds (N d : ℕ) :
    ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d ∧ (N : ℝ) / d < ((N / d : ℕ) : ℝ) + 1 := by
  refine ⟨Nat.cast_div_le, ?_⟩
  have h := Nat.lt_floor_add_one ((N : ℝ) / d)
  rwa [Nat.floor_div_eq_div] at h

/-- `Σ_{d ≤ N} Λ(d) = ψ(N) ≤ (log 4 + 4) N` (Chebyshev's bound in Mathlib). -/
lemma sum_vonMangoldt_Icc_le (N : ℕ) : ∑ d ∈ Icc 1 N, Λ d ≤ (Real.log 4 + 4) * N := by
  have h := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) (Nat.cast_nonneg N)
  have he : Chebyshev.psi (N : ℝ) = ∑ d ∈ Icc 1 N, Λ d := by
    rw [Chebyshev.psi, Nat.floor_natCast]
    rfl
  rw [he] at h
  exact h

/-- `0 ≤ N Σ Λ(d)/d − log N! ≤ (log 4 + 4) N`. -/
lemma mul_sum_div_sub_log_factorial_bounds (N : ℕ) :
    0 ≤ (N : ℝ) * ∑ d ∈ Icc 1 N, Λ d / d - Real.log (N.factorial : ℝ) ∧
      (N : ℝ) * ∑ d ∈ Icc 1 N, Λ d / d - Real.log (N.factorial : ℝ) ≤ (Real.log 4 + 4) * N := by
  rw [mul_sum_div_sub_log_factorial]
  constructor
  · refine Finset.sum_nonneg fun d _ => ?_
    have := (natCast_div_bounds N d).1
    exact mul_nonneg vonMangoldt_nonneg (by linarith)
  · refine le_trans (Finset.sum_le_sum fun d _ => ?_) (sum_vonMangoldt_Icc_le N)
    have := (natCast_div_bounds N d).2
    exact mul_le_of_le_one_right vonMangoldt_nonneg (by linarith)

lemma log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with h0 | _
  · subst h0; simp
  have h1 : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
  have hpos : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  calc Real.log (N.factorial : ℝ) ≤ Real.log ((N : ℝ) ^ N) := Real.log_le_log hpos h1
    _ = N * Real.log N := by rw [Real.log_pow]

lemma log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0; simp
  have h := Real.pow_div_factorial_le_exp (x := (N : ℝ)) (Nat.cast_nonneg N) N
  have hpos : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : (N : ℝ) ^ N ≤ Real.exp N * N.factorial := by
    rw [div_le_iff₀ hpos] at h; exact h
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp] at h3
  linarith

lemma sum_one_div_eq_harmonic (N : ℕ) : ∑ n ∈ Icc 1 N, (1 : ℝ) / n = (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [one_div]

/-- Two-sided form: `−2 ≤ Σ_{n ≤ N} (Λ(n) − 1)/n ≤ log 4 + 4`. -/
theorem sum_vonMangoldt_sub_one_div_bounds (N : ℕ) :
    -2 ≤ ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) - 1) / n ∧
      ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) - 1) / n ≤ Real.log 4 + 4 := by
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0; simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]
    constructor <;> linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [sub_div, Finset.sum_sub_distrib]
  set S := ∑ d ∈ Icc 1 N, Λ d / d with hS
  rw [sum_one_div_eq_harmonic]
  have hH1 := log_add_one_le_harmonic N
  have hH2 := harmonic_le_one_add_log N
  have hlogN : Real.log N ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
    Real.log_le_log hNpos (by push_cast; linarith)
  obtain ⟨hg0, hg1⟩ := mul_sum_div_sub_log_factorial_bounds N
  rw [← hS] at hg0 hg1
  have hL1 := log_factorial_le N
  have hL2 := log_factorial_ge N
  have hS1 : Real.log N - 1 ≤ S := by
    have : (N : ℝ) * (Real.log N - 1) ≤ N * S := by linarith
    exact le_of_mul_le_mul_left this hNpos
  have hS2 : S ≤ Real.log N + (Real.log 4 + 4) := by
    have : (N : ℝ) * S ≤ N * (Real.log N + (Real.log 4 + 4)) := by linarith
    exact le_of_mul_le_mul_left this hNpos
  constructor <;> linarith

/-- **Explicit normalization**: `|Σ_{n ≤ N} (Λ(n) − 1)/n| ≤ log 4 + 4` for every `N`. -/
theorem abs_sum_vonMangoldt_sub_one_div_le_explicit (N : ℕ) :
    |∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) - 1) / n| ≤ Real.log 4 + 4 := by
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  obtain ⟨h1, h2⟩ := sum_vonMangoldt_sub_one_div_bounds N
  exact abs_le.mpr ⟨by linarith, h2⟩

/-- The paper value `log 4 + 6` (DERIVATION.md Step 0). -/
theorem abs_sum_vonMangoldt_sub_one_div_le_paper (N : ℕ) :
    |∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) - 1) / n| ≤ Real.log 4 + 6 := by
  have := abs_sum_vonMangoldt_sub_one_div_le_explicit N
  linarith

/-- **The normalization** (packet statement). -/
theorem abs_sum_vonMangoldt_sub_one_div_le :
    ∃ B : ℝ, ∀ N : ℕ,
      |∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) - 1) / n| ≤ B :=
  ⟨Real.log 4 + 4, abs_sum_vonMangoldt_sub_one_div_le_explicit⟩

end DesertTargetAudit.V265
