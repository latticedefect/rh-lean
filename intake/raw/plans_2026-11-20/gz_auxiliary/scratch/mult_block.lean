

/-! ## The multiplicity door -/

/-- An auxiliary integer of multiplicity `m` at `x` with excess `E`: a nonzero integer `N` divisible by `p^{mult p}` for the
primes `p ∈ S`, the divisibility dominating `m · Sz x`, and `log |N| ≤ m (x log x − (1 + γ) x) + E`. On the proof path it is
the input of the Stepanov count on the `Gz` door with the count taken `m` times and the excess paid once. -/
structure GzAuxM (x : ℝ) (m : ℕ) (E : ℝ) where
  S : Finset ℕ
  prime : ∀ p ∈ S, p.Prime
  mult : ℕ → ℕ
  N : ℤ
  ne_zero : N ≠ 0
  dvd : ∀ p ∈ S, ((p ^ mult p : ℕ) : ℤ) ∣ N
  count : (m : ℝ) * Sz x ≤ ∑ p ∈ S, (mult p : ℝ) * Real.log p
  size : Real.log |(N : ℝ)| ≤ (m : ℝ) * (x * Real.log x - (1 + Real.eulerMascheroniConstant) * x) + E

/-- An auxiliary integer of multiplicity `m > 0` at `x` with excess `E` gives `Gz x ≤ E / m`. On the proof path it is the
Stepanov count applied to the Guinand–Weil sum, divided by the multiplicity. -/
theorem Gz_le_of_auxM {x E : ℝ} {m : ℕ} (hm : 0 < m) (A : GzAuxM x m E) : Gz x ≤ E / m := by
  have h := RH.StepanovM5.sum_mult_log_le_log_abs A.prime A.mult A.ne_zero A.dvd
  have h1 := A.count
  have h2 := A.size
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hG : (m : ℝ) * Gz x
      = (m : ℝ) * Sz x - (m : ℝ) * (x * Real.log x - (1 + Real.eulerMascheroniConstant) * x) := by
    unfold Gz; ring
  rw [le_div_iff₀ hm', mul_comm]
  linarith

/-- **Door: auxiliary integers of multiplicity `m ≥ x^{1/2−ε}` with excess `C x^{1+ε}` at every large `x`, for every
`ε > 0`, give the Riemann hypothesis.** On the proof path it is the Stepanov count with multiplicity feeding the `Gz` door
from above: the count is taken `m` times and the excess of order `x` is paid once. -/
theorem riemannHypothesis_of_gzAuxM
    (h : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      ∃ m : ℕ, x ^ (1 / 2 - ε) ≤ m ∧ Nonempty (GzAuxM x m (C * x ^ (1 + ε)))) :
    _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_Gz_bound 1 (Or.inl rfl) fun ε hε => ?_
  obtain ⟨C, X0, hX⟩ := h (ε / 2) (by linarith)
  refine ⟨max C 0, max X0 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := by linarith
  obtain ⟨m, hm, ⟨A⟩⟩ := hX x (le_trans (le_max_left _ _) hx)
  have hapos : 0 < x ^ (1 / 2 - ε / 2) := Real.rpow_pos_of_pos hxpos _
  have hmpos' : (0 : ℝ) < m := lt_of_lt_of_le hapos hm
  have hmpos : 0 < m := by exact_mod_cast hmpos'
  have hG := Gz_le_of_auxM hmpos A
  have hbpos : 0 < x ^ (1 + ε / 2) := Real.rpow_pos_of_pos hxpos _
  have hC : C * x ^ (1 + ε / 2) ≤ max C 0 * x ^ (1 + ε / 2) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hbpos.le
  have hnum : 0 ≤ max C 0 * x ^ (1 + ε / 2) := mul_nonneg (le_max_right _ _) hbpos.le
  have hpow : x ^ (1 + ε / 2) / x ^ (1 / 2 - ε / 2) = x ^ (1 / 2 + ε) := by
    rw [← Real.rpow_sub hxpos]; ring_nf
  calc 1 * Gz x = Gz x := one_mul _
    _ ≤ C * x ^ (1 + ε / 2) / m := hG
    _ ≤ max C 0 * x ^ (1 + ε / 2) / m := div_le_div_of_nonneg_right hC hmpos'.le
    _ ≤ max C 0 * x ^ (1 + ε / 2) / x ^ (1 / 2 - ε / 2) := div_le_div_of_nonneg_left hnum hapos hm
    _ = max C 0 * x ^ (1 / 2 + ε) := by rw [mul_div_assoc, hpow]

/-- An auxiliary integer at `x` with excess `E` is an auxiliary integer of multiplicity `1` at `x` with excess `E`. On the
proof path it places the multiplicity-one door inside the multiplicity door. -/
def GzAux.toM {x E : ℝ} (A : GzAux x E) : GzAuxM x 1 E where
  S := A.S
  prime := A.prime
  mult := A.mult
  N := A.N
  ne_zero := A.ne_zero
  dvd := A.dvd
  count := by simpa using A.count
  size := by simpa using A.size

/-- The `m`-th power of an auxiliary integer at `x` with excess `E`, with the multiplicities times `m`, is an auxiliary
integer of multiplicity `m` at `x` with excess `m E`. On the proof path it is the naive multiplicity: the power pays the
excess `m` times and gains nothing on the door. -/
def GzAux.pow {x E : ℝ} (A : GzAux x E) (m : ℕ) : GzAuxM x m ((m : ℝ) * E) where
  S := A.S
  prime := A.prime
  mult := fun p => m * A.mult p
  N := A.N ^ m
  ne_zero := pow_ne_zero _ A.ne_zero
  dvd := fun p hp => by
    rw [mul_comm, pow_mul, Nat.cast_pow]
    exact pow_dvd_pow_of_dvd (A.dvd p hp) m
  count := by
    have h := A.count
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    calc (m : ℝ) * Sz x ≤ (m : ℝ) * ∑ p ∈ A.S, (A.mult p : ℝ) * Real.log p :=
          mul_le_mul_of_nonneg_left h hm
      _ = ∑ p ∈ A.S, ((m * A.mult p : ℕ) : ℝ) * Real.log p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          push_cast; ring
  size := by
    have h := A.size
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [Int.cast_pow, abs_pow, Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_left h hm]

/-- For `x ≥ 1`, the integer `(⌊x⌋!)^m`, with the multiplicities `m · v_p(⌊x⌋!)`, is an auxiliary integer of multiplicity `m`
at `x` with excess `m (γ x + log x + 1)`. On the proof path it is the factorial raised to the multiplicity, whose excess over
`m` is the factorial's `γ x + log x + 1`, unchanged. -/
noncomputable def factorialAuxM {x : ℝ} (hx : 1 ≤ x) (m : ℕ) :
    GzAuxM x m ((m : ℝ) * (Real.eulerMascheroniConstant * x + Real.log x + 1)) :=
  (factorialAux hx).pow m

open ArithmeticFunction Finset in
/-- `Sz x = Σ_{p ≤ x prime} log p · s_p` with `s_p = Σ_{n ≤ x, n a power of p} (x/n − 1)`. On the proof path it regroups the
count of the `Gz` door over the primes, the exponents an auxiliary integer is asked for. -/
theorem Sz_eq_sum_primes (x : ℝ) :
    Sz x = ∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log p *
      ∑ n ∈ Icc 1 ⌊x⌋₊, (if IsPrimePow n ∧ n.minFac = p then x / n - 1 else 0) := by
  have hΛ : ∀ n ∈ Icc 1 ⌊x⌋₊, (Λ n : ℝ) = ∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime,
      (if IsPrimePow n ∧ n.minFac = p then Real.log p else 0) := by
    intro n hn
    by_cases hpp : IsPrimePow n
    · have hmem : n.minFac ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime := by
        have hn1 := (mem_Icc.1 hn)
        simp only [mem_filter, mem_range]
        refine ⟨Nat.lt_succ_of_le (le_trans (Nat.minFac_le (by omega)) hn1.2), ?_⟩
        exact Nat.minFac_prime (by rintro rfl; exact hpp.ne_one rfl)
      simp only [hpp, true_and]
      rw [Finset.sum_ite_eq _ _ _, if_pos hmem, vonMangoldt_apply, if_pos hpp]
    · simp [hpp, vonMangoldt_apply]
  rw [Sz, sum_congr rfl fun n hn => by rw [hΛ n hn, sum_mul], sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  split_ifs <;> ring

open ArithmeticFunction Finset in
/-- **The rounding is paid once.** For `x ≥ 0` and every `m`, there is a nonzero integer `N = ∏_{p ≤ x} p^{mult p}` with
`log |N| = Σ mult p log p`, `m · Sz x ≤ Σ mult p log p ≤ m · Sz x + Σ_{p ≤ x} log p`. On the proof path it is the auxiliary of
multiplicity `m` whose total excess over `m · Sz x` is `θ(x)`, not `m` times the factorial's rounding; its size is given only
through `Sz x`, which is what the multiplicity door asks to know without it. -/
theorem exists_aux_rounding_once {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    ∃ (mult : ℕ → ℕ) (N : ℤ), N ≠ 0 ∧
      (∀ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, ((p ^ mult p : ℕ) : ℤ) ∣ N) ∧
      Real.log |(N : ℝ)| = ∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, (mult p : ℝ) * Real.log p ∧
      (m : ℝ) * Sz x ≤ ∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, (mult p : ℝ) * Real.log p ∧
      ∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, (mult p : ℝ) * Real.log p
        ≤ (m : ℝ) * Sz x + ∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log p := by
  set P := (range (⌊x⌋₊ + 1)).filter Nat.Prime with hP
  set s : ℕ → ℝ := fun p =>
    ∑ n ∈ Icc 1 ⌊x⌋₊, (if IsPrimePow n ∧ n.minFac = p then x / n - 1 else 0) with hs
  have hs0 : ∀ p, 0 ≤ s p := by
    intro p
    refine sum_nonneg fun n hn => ?_
    split_ifs
    · have hn1 := mem_Icc.1 hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1.1
      have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn1.2) (Nat.floor_le hx)
      rw [sub_nonneg, le_div_iff₀ hnpos, one_mul]
      exact hnx
    · exact le_refl 0
  have hSz : Sz x = ∑ p ∈ P, Real.log p * s p := Sz_eq_sum_primes x
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => (mem_filter.1 hp).2
  have hlog0 : ∀ p ∈ P, 0 ≤ Real.log p := fun p _ => Real.log_natCast_nonneg p
  refine ⟨fun p => ⌈(m : ℝ) * s p⌉₊, ((∏ p ∈ P, p ^ ⌈(m : ℝ) * s p⌉₊ : ℕ) : ℤ), ?_, ?_, ?_, ?_, ?_⟩
  · have : 0 < ∏ p ∈ P, p ^ ⌈(m : ℝ) * s p⌉₊ :=
      prod_pos fun p hp => pow_pos (hPp p hp).pos _
    exact_mod_cast this.ne'
  · intro p hp
    exact Int.natCast_dvd_natCast.2 (dvd_prod_of_mem (fun p => p ^ ⌈(m : ℝ) * s p⌉₊) hp)
  · rw [Int.cast_natCast, Nat.cast_prod, abs_of_nonneg (prod_nonneg fun p _ => by positivity),
      Real.log_prod (fun p hp => by have := (hPp p hp).pos; positivity)]
    refine sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · rw [hSz, mul_sum]
    refine sum_le_sum fun p hp => ?_
    have := Nat.le_ceil ((m : ℝ) * s p)
    nlinarith [hlog0 p hp]
  · rw [hSz, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg m) (hs0 p))
    nlinarith [hlog0 p hp]

end RH.GzAuxiliary
