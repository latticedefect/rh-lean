
/-! ## The first auxiliary: the factorial -/

open scoped ArithmeticFunction

open ArithmeticFunction Finset in
/-- `log n! = Σ_{1 ≤ d ≤ n} Λ(d) ⌊n/d⌋`. On the proof path it is the count of the factorial auxiliary: the factorial's
divisibility read against the von Mangoldt sum `Sz`. -/
theorem log_factorial_eq_sum_vonMangoldt (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ d ∈ Icc 1 n, (Λ d : ℝ) * ((n / d : ℕ) : ℝ) := by
  have h := sum_Ioc_mul_zeta_eq_sum (Λ : ArithmeticFunction ℝ) n
  rw [vonMangoldt_mul_zeta] at h
  rw [show Icc 1 n = Ioc 0 n from rfl, ← h]
  simp only [log_apply]
  clear h
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le k), ← ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity), add_comm]

open Finset in
/-- `log n! = Σ_{p ≤ n prime} v_p(n!) log p`. On the proof path it identifies the factorial's divisibility sum with its
logarithm, the count side of the factorial auxiliary. -/
theorem log_factorial_eq_sum_factorization (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ p ∈ (range (n + 1)).filter Nat.Prime,
      ((n.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  refine Finsupp.sum_of_support_subset _ ?_ _ (by simp)
  intro p hp
  rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
  simp only [mem_filter, mem_range]
  exact ⟨Nat.lt_succ_of_le ((Nat.Prime.dvd_factorial hp.1).1 hp.2.1), hp.1⟩

/-- `log n! ≤ n log n − n + (log n)/2 + 1` for `n ≥ 1` (Stirling's sequence is at most its value `e/√2` at `1`). On the proof
path it is the size side of the factorial auxiliary. -/
theorem log_factorial_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ n * Real.log n - n + Real.log n / 2 + 1 := by
  have hs : Stirling.stirlingSeq n ≤ Real.exp 1 / √2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
    simpa [Stirling.stirlingSeq_one] using this
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hD : 0 < √(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have hspos : 0 < Stirling.stirlingSeq n := by
    rw [Stirling.stirlingSeq.eq_1]; positivity
  have heq : (n.factorial : ℝ) =
      Stirling.stirlingSeq n * (√(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by
    rw [Stirling.stirlingSeq.eq_1]; field_simp
  have h1 : Real.log (Stirling.stirlingSeq n) ≤ 1 - Real.log 2 / 2 := by
    calc Real.log (Stirling.stirlingSeq n) ≤ Real.log (Real.exp 1 / √2) := Real.log_le_log hspos hs
      _ = 1 - Real.log 2 / 2 := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_exp, Real.log_sqrt (by norm_num)]
  rw [heq, Real.log_mul hspos.ne' hD.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_sqrt (by positivity), Real.log_mul (by norm_num) hnpos.ne', Real.log_pow,
    Real.log_div hnpos.ne' (by positivity), Real.log_exp]
  nlinarith

/-- `log ⌊x⌋! ≤ x log x − x + log x + 1` for `x ≥ 1`. On the proof path it is the size of the factorial auxiliary. -/
theorem log_floor_factorial_le {x : ℝ} (hx : 1 ≤ x) :
    Real.log ((⌊x⌋₊).factorial : ℝ) ≤ x * Real.log x - x + Real.log x + 1 := by
  set n := ⌊x⌋₊ with hn_def
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1r
  have hlognx : Real.log n ≤ Real.log x := Real.log_le_log hnpos hnx
  have hxpos : 0 < x := by linarith
  have hq : 1 - (x / n)⁻¹ ≤ Real.log (x / n) := Real.one_sub_inv_le_log_of_pos (by positivity)
  rw [Real.log_div hxpos.ne' hnpos.ne', inv_div] at hq
  have hq' : x - n ≤ x * (Real.log x - Real.log n) := by
    have := mul_le_mul_of_nonneg_left hq hxpos.le
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hxpos.ne'] at this
    exact this
  have hmono : (n : ℝ) * Real.log n - n ≤ x * Real.log x - x := by
    nlinarith [mul_nonneg (sub_nonneg.2 hnx) hlogn]
  have := log_factorial_le n hn1
  linarith

/-- For `x ≥ 1`, the factorial `⌊x⌋!`, with the primes up to `⌊x⌋` and the multiplicities `v_p(⌊x⌋!)`, is an auxiliary integer
at `x` with excess `γ x + log x + 1`. On the proof path it is the first auxiliary of the `Gz` door, the one a construction
must beat by `e^{−γ x}`. -/
noncomputable def factorialAux {x : ℝ} (hx : 1 ≤ x) :
    GzAux x (Real.eulerMascheroniConstant * x + Real.log x + 1) where
  S := (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime
  prime := fun p hp => (Finset.mem_filter.1 hp).2
  mult := fun p => (⌊x⌋₊).factorial.factorization p
  N := ((⌊x⌋₊).factorial : ℤ)
  ne_zero := by exact_mod_cast (Nat.factorial_pos _).ne'
  dvd := fun p _ => Int.natCast_dvd_natCast.2 (Nat.ordProj_dvd _ p)
  count := by
    rw [← log_factorial_eq_sum_factorization, log_factorial_eq_sum_vonMangoldt, Sz]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
    rw [← Nat.floor_div_natCast]
    have := Nat.lt_floor_add_one (x / d)
    linarith
  size := by
    have h := log_floor_factorial_le hx
    have : |((((⌊x⌋₊).factorial : ℤ)) : ℝ)| = ((⌊x⌋₊).factorial : ℝ) := by
      rw [Int.cast_natCast, abs_of_pos (by exact_mod_cast Nat.factorial_pos _)]
    rw [this]
    linarith

/-- For `x ≥ 1`, `Gz x ≤ γ x + log x + 1`. On the proof path it is the bound the factorial auxiliary gives on the `Gz` door,
short of the door's `C x^{1/2+ε}` by `γ x`. -/
theorem Gz_le_factorial {x : ℝ} (hx : 1 ≤ x) :
    Gz x ≤ Real.eulerMascheroniConstant * x + Real.log x + 1 :=
  Gz_le_of_aux (factorialAux hx)

open Finset in
/-- For `x ≥ 0`, `Gz x = Σ_{n ≤ x} Λ(n) {x/n} − ψ(x) + γ x + (log ⌊x⌋! − x log x + x)`. On the proof path it is the
factorial auxiliary's miss written exactly: the sawtooth sum against `ψ` and Stirling's remainder. -/
theorem Gz_eq_sawtooth {x : ℝ} (hx : 0 ≤ x) :
    Gz x = (∑ n ∈ Icc 1 ⌊x⌋₊, (Λ n : ℝ) * Int.fract (x / n)) - (∑ n ∈ Icc 1 ⌊x⌋₊, (Λ n : ℝ))
      + Real.eulerMascheroniConstant * x
      + (Real.log ((⌊x⌋₊).factorial : ℝ) - x * Real.log x + x) := by
  have hS : Sz x = (∑ n ∈ Icc 1 ⌊x⌋₊, (Λ n : ℝ) * Int.fract (x / n))
      + Real.log ((⌊x⌋₊).factorial : ℝ) - (∑ n ∈ Icc 1 ⌊x⌋₊, (Λ n : ℝ)) := by
    rw [log_factorial_eq_sum_vonMangoldt, Sz, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    have hq : 0 ≤ x / d := by positivity
    rw [← Nat.floor_div_natCast, Int.fract, ← Int.natCast_floor_eq_floor hq, Int.cast_natCast]
    ring
  unfold Gz
  rw [hS]
  ring

end RH.GzAuxiliary
