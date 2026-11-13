import RiemannHypothesis.WeilForm
import Mathlib.NumberTheory.Chebyshev

namespace RiemannHypothesis.CombFloor

open ArithmeticFunction

/-- The comb is empty below the first prime: for `x < 2` the only term is
`Λ(1) = 0`. -/
theorem primeComb_eq_zero_of_lt_two (x : ℝ) (hx : x < 2) (g : ℝ → ℝ) :
    primeComb x g = 0 := by
  unfold primeComb
  apply Finset.sum_eq_zero
  intro n hn
  rw [Finset.mem_Icc] at hn
  have hfloor : ⌊x⌋₊ < 2 := by
    rw [Nat.floor_lt' (by norm_num : (2 : ℕ) ≠ 0)]
    exact_mod_cast hx
  have hn1 : n = 1 := by omega
  subst hn1
  simp [ArithmeticFunction.vonMangoldt_apply_one]

/-- Abel summation (discrete, on `Icc 1 N`): with partial sums `A_k = Σ_{n≤k} a n`,
`Σ_{n≤N} a n · b n = A_N · b_N + Σ_{k<N, k≥1} A_k · (b_k − b_{k+1})`. -/
theorem abel_Icc (a b : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, a n * b n
      = (∑ n ∈ Finset.Icc 1 N, a n) * b N
        + ∑ k ∈ Finset.Ico 1 N, (∑ n ∈ Finset.Icc 1 k, a n) * (b k - b (k + 1)) := by
  induction N with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1), ih]
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM; simp
    · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ M)]
      ring

/-- Telescoping bound `Σ_{k<N} k·((√k)⁻¹ − (√(k+1))⁻¹) ≤ √N`, the sharp weight
column that carries the constant `2`. Proved by induction; the step reduces to
`4·M·(M+1) ≤ (2M+1)²`. -/
theorem sqrt_weight_sum_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (k : ℝ) * ((Real.sqrt k)⁻¹ - (Real.sqrt (k + 1))⁻¹)
      ≤ Real.sqrt N := by
  induction N with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM; simp
    · have hs : (0:ℝ) < Real.sqrt M := Real.sqrt_pos.mpr (by exact_mod_cast hM)
      have ht : (0:ℝ) < Real.sqrt (M + 1) := Real.sqrt_pos.mpr (by positivity)
      have hs2 : Real.sqrt M ^ 2 = (M:ℝ) := Real.sq_sqrt (by positivity)
      have ht2 : Real.sqrt (M + 1) ^ 2 = (M:ℝ) + 1 := Real.sq_sqrt (by positivity)
      have hmul : Real.sqrt (M + 1) * Real.sqrt (M + 1) = (M:ℝ) + 1 :=
        Real.mul_self_sqrt (by positivity)
      have e1 : (M:ℝ) * (Real.sqrt M)⁻¹ = Real.sqrt M := by field_simp; nlinarith [hs2]
      have h2st : 2 * Real.sqrt M * Real.sqrt (M + 1) ≤ 2 * M + 1 := by
        nlinarith [sq_nonneg (Real.sqrt M - Real.sqrt (M + 1)), mul_nonneg hs.le ht.le, hs2, ht2]
      have hR : 2 * Real.sqrt M - Real.sqrt (M + 1) ≤ (M:ℝ) * (Real.sqrt (M + 1))⁻¹ := by
        rw [mul_comm (M:ℝ), ← div_eq_inv_mul, le_div_iff₀ ht]; nlinarith [h2st, hmul]
      have key : (M:ℝ) * ((Real.sqrt M)⁻¹ - (Real.sqrt (M + 1))⁻¹)
          ≤ Real.sqrt (M + 1) - Real.sqrt M := by rw [mul_sub, e1]; linarith [hR]
      linarith [ih, key]

/-- The comb floor over a natural cutoff: `Σ_{n≤N} Λ(n)/√n ≤ 2(log 4 + 4)√N`,
by Abel summation against `ψ(N) ≤ (log 4 + 4)·N` and the sharp weight bound. -/
theorem nat_vonMangoldt_div_sqrt_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, Λ n / Real.sqrt n ≤ 2 * (Real.log 4 + 4) * Real.sqrt N := by
  have hbridge : ∀ k : ℕ, ∑ n ∈ Finset.Icc 1 k, Λ n = Chebyshev.psi (k : ℝ) := by
    intro k
    have hset : Finset.Icc 1 k = Finset.Ioc 0 k := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    unfold Chebyshev.psi
    rw [Nat.floor_natCast, hset]
  set C := Real.log 4 + 4 with hC
  have hCnn : 0 ≤ C := by rw [hC]; positivity
  have hAbound : ∀ k : ℕ, (∑ n ∈ Finset.Icc 1 k, Λ n) ≤ C * k := by
    intro k; rw [hbridge k]; exact Chebyshev.psi_le_const_mul_self (by positivity)
  have hNs : ∀ n : ℕ, (n:ℝ) * (Real.sqrt n)⁻¹ = Real.sqrt n := by
    intro n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have hpos : (0:ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast h)
      field_simp
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ (n:ℝ) by positivity)]
  have hwnn : ∀ k : ℕ, 1 ≤ k → 0 ≤ (Real.sqrt k)⁻¹ - (Real.sqrt (k+1))⁻¹ := by
    intro k hk
    have h1 : (0:ℝ) < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
    have h2 : Real.sqrt k ≤ Real.sqrt (k+1) := Real.sqrt_le_sqrt (by linarith)
    have h3 : (Real.sqrt (k+1))⁻¹ ≤ (Real.sqrt k)⁻¹ := by gcongr
    linarith
  have habel := abel_Icc (fun n => (Λ n : ℝ)) (fun n => (Real.sqrt n)⁻¹) N
  simp only [Nat.cast_add, Nat.cast_one] at habel
  rw [show (∑ n ∈ Finset.Icc 1 N, Λ n / Real.sqrt n)
        = ∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) * (Real.sqrt n)⁻¹ from by
      apply Finset.sum_congr rfl; intro n _; rw [div_eq_mul_inv]]
  rw [habel]
  have hterm1 : (∑ n ∈ Finset.Icc 1 N, Λ n) * (Real.sqrt N)⁻¹ ≤ C * Real.sqrt N := by
    calc (∑ n ∈ Finset.Icc 1 N, Λ n) * (Real.sqrt N)⁻¹
        ≤ (C * N) * (Real.sqrt N)⁻¹ := mul_le_mul_of_nonneg_right (hAbound N) (by positivity)
      _ = C * ((N:ℝ) * (Real.sqrt N)⁻¹) := by ring
      _ = C * Real.sqrt N := by rw [hNs N]
  have hterm2 : (∑ k ∈ Finset.Ico 1 N, (∑ n ∈ Finset.Icc 1 k, Λ n)
        * ((Real.sqrt k)⁻¹ - (Real.sqrt (k+1))⁻¹)) ≤ C * Real.sqrt N := by
    calc (∑ k ∈ Finset.Ico 1 N, (∑ n ∈ Finset.Icc 1 k, Λ n)
            * ((Real.sqrt k)⁻¹ - (Real.sqrt (k+1))⁻¹))
        ≤ ∑ k ∈ Finset.Ico 1 N, C * ((k:ℝ) * ((Real.sqrt k)⁻¹ - (Real.sqrt (k+1))⁻¹)) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_Ico] at hk
          have hwk := hwnn k hk.1
          calc (∑ n ∈ Finset.Icc 1 k, Λ n) * ((Real.sqrt k)⁻¹ - (Real.sqrt (k+1))⁻¹)
              ≤ (C * k) * ((Real.sqrt k)⁻¹ - (Real.sqrt (k+1))⁻¹) :=
                mul_le_mul_of_nonneg_right (hAbound k) hwk
            _ = C * ((k:ℝ) * ((Real.sqrt k)⁻¹ - (Real.sqrt (k+1))⁻¹)) := by ring
      _ = C * ∑ k ∈ Finset.Ico 1 N, ((k:ℝ) * ((Real.sqrt k)⁻¹ - (Real.sqrt (k+1))⁻¹)) := by
          rw [Finset.mul_sum]
      _ ≤ C * ∑ k ∈ Finset.range N, ((k:ℝ) * ((Real.sqrt k)⁻¹ - (Real.sqrt (k+1))⁻¹)) := by
          apply mul_le_mul_of_nonneg_left _ hCnn
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
          · intro k _ _
            rcases Nat.eq_zero_or_pos k with h | h
            · subst h; simp
            · exact mul_nonneg (by positivity) (hwnn k h)
      _ ≤ C * Real.sqrt N := mul_le_mul_of_nonneg_left (sqrt_weight_sum_le N) hCnn
  have hsum : (∑ n ∈ Finset.Icc 1 N, Λ n) * (Real.sqrt N)⁻¹
        + (∑ k ∈ Finset.Ico 1 N, (∑ n ∈ Finset.Icc 1 k, Λ n)
            * ((Real.sqrt k)⁻¹ - (Real.sqrt (k+1))⁻¹)) ≤ 2 * C * Real.sqrt N := by
    linarith [hterm1, hterm2]
  linarith [hsum]

/-- **The comb floor**: the comb's weight column is Chebyshev-bounded —
`Σ_{n ≤ x} Λ(n)/√n ≤ 2·(log 4 + 4)·√x` for `1 ≤ x`. Partial summation
(dyadic or Abel) against `ψ(x) ≤ (log 4 + 4)x`. -/
theorem sum_vonMangoldt_div_sqrt_le (x : ℝ) (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt n
      ≤ 2 * (Real.log 4 + 4) * Real.sqrt x := by
  have hconst : (0:ℝ) ≤ 2 * (Real.log 4 + 4) := by
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4); linarith
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt n
      ≤ 2 * (Real.log 4 + 4) * Real.sqrt ⌊x⌋₊ := nat_vonMangoldt_div_sqrt_le ⌊x⌋₊
    _ ≤ 2 * (Real.log 4 + 4) * Real.sqrt x :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le (by linarith))) hconst

end RiemannHypothesis.CombFloor
