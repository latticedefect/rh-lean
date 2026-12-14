import OAI.NumberTheory.ABC.Main

/-!
# The abc row: old results from OpenAI's abc

OpenAI's `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul` (the port at `Ports/OpenaiErh`): for every `ε > 0` there
is `K` with `c < K · rad(abc)^{1+ε}` for every coprime `a + b = c`. From it, by the classical deductions:

* `fermat_catalan_bound`: for every `δ > 0` there is `C` with `z^r ≤ C` whenever `x^p + y^q = z^r`, `x, y` coprime
  and positive, and `1/p + 1/q + 1/r ≤ 1 − δ`. With `ε = δ/2`, `rad ≤ xyz ≤ c^{1/p+1/q+1/r}` gives `c^{δ/2} < K`.
* `sum_inv_le`: `1/p + 1/q + 1/r < 1` forces `1/p + 1/q + 1/r ≤ 41/42` (attained at `(2, 3, 7)`).
* `fermat_catalan`: the Fermat–Catalan conjecture: finitely many triples `(x^p, y^q, z^r)` over all exponents.
* `fermat_catalan_fixed`: for fixed exponents with `1/p + 1/q + 1/r < 1`, finitely many coprime solutions.
* `asymptotic_fermat`: `xⁿ + yⁿ = zⁿ` has no coprime positive solution once `n` is large.
-/

set_option autoImplicit false

open OAI.NumberTheory.ABC

namespace RH.AbcRow

/-! ## The radical -/

/-- The radical of a positive integer is at most the integer. -/
theorem radical_le {n : ℕ} (hn : 0 < n) : radical n ≤ n :=
  Nat.le_of_dvd hn (by simpa [radical] using Nat.prod_primeFactors_dvd n)

/-- `rad(xᵃ yᵇ zᶜ) = rad(xyz)` for positive exponents and positive `x, y, z`. -/
theorem radical_pow_mul_pow_mul_pow {x y z a b c : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    radical (x ^ a * y ^ b * z ^ c) = radical (x * y * z) := by
  unfold radical
  congr 1
  rw [Nat.primeFactors_mul (mul_ne_zero (pow_ne_zero a hx) (pow_ne_zero b hy)) (pow_ne_zero c hz),
    Nat.primeFactors_mul (pow_ne_zero a hx) (pow_ne_zero b hy), Nat.primeFactors_mul (mul_ne_zero hx hy) hz,
    Nat.primeFactors_mul hx hy, Nat.primeFactors_pow x ha, Nat.primeFactors_pow y hb, Nat.primeFactors_pow z hc]

/-- If `u` and `v` are coprime and `u + v = w`, the three are pairwise coprime. -/
theorem pairwise_coprime_of_add {u v w : ℕ} (huv : Nat.Coprime u v) (h : u + v = w) :
    ({u, v, w} : Set ℕ).Pairwise Nat.Coprime := by
  have huw : Nat.Coprime u w := by rw [← h]; exact Nat.coprime_self_add_right.2 huv
  have hvw : Nat.Coprime v w := by rw [← h]; exact Nat.coprime_add_self_right.2 huv.symm
  intro i hi j hj hij
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · exact absurd rfl hij
  · exact huv
  · exact huw
  · exact huv.symm
  · exact absurd rfl hij
  · exact hvw
  · exact huw.symm
  · exact hvw.symm
  · exact absurd rfl hij

/-! ## The Fermat–Catalan bound -/

/-- For `δ > 0` there is `C` such that `z ^ r ≤ C` whenever `x ^ p + y ^ q = z ^ r` with `x, y` positive and coprime,
`p, q, r` positive and `1/p + 1/q + 1/r ≤ 1 − δ`. On the abc row: OpenAI's abc at `ε = δ/2`, with
`rad(x^p y^q z^r) ≤ xyz ≤ (z^r)^{1/p + 1/q + 1/r}`. -/
theorem fermat_catalan_bound {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℕ, ∀ x y z p q r : ℕ, 0 < x → 0 < y →
    0 < p → 0 < q → 0 < r → Nat.Coprime x y → (1 / p + 1 / q + 1 / r : ℝ) ≤ 1 - δ →
    x ^ p + y ^ q = z ^ r → z ^ r ≤ C := by
  obtain ⟨K, hK⟩ := abc.variants.lt_constant_mul (δ / 2) (by positivity)
  refine ⟨⌈K ^ (2 / δ)⌉₊, fun x y z p q r hx hy hp hq hr hxy hμ h => ?_⟩
  have hc0 : 0 < z ^ r := by rw [← h]; positivity
  have hz : 0 < z := by
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · rw [zero_pow hr.ne'] at hc0; exact absurd hc0 (lt_irrefl 0)
    · exact hz
  have key := hK _ _ _ (pow_pos hx p) (pow_pos hy q) hc0
    (pairwise_coprime_of_add (Nat.Coprime.pow p q hxy) h) h
  rw [radical_pow_mul_pow_mul_pow hx.ne' hy.ne' hz.ne' hp.ne' hq.ne' hr.ne'] at key
  have hc1 : (1 : ℝ) ≤ ((z ^ r : ℕ) : ℝ) := by exact_mod_cast hc0
  have hcpos : (0 : ℝ) < ((z ^ r : ℕ) : ℝ) := by linarith
  have root : ∀ w k : ℕ, 0 < k → w ^ k ≤ z ^ r → (w : ℝ) ≤ ((z ^ r : ℕ) : ℝ) ^ (1 / (k : ℝ)) := by
    intro w k hk hw
    calc (w : ℝ) = ((w : ℝ) ^ k) ^ (1 / (k : ℝ)) := by
          rw [one_div, Real.pow_rpow_inv_natCast (by positivity) hk.ne']
      _ ≤ ((z ^ r : ℕ) : ℝ) ^ (1 / (k : ℝ)) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hw) (by positivity)
  have hxle := root x p hp (by rw [← h]; exact Nat.le_add_right _ _)
  have hyle := root y q hq (by rw [← h]; exact Nat.le_add_left _ _)
  have hzle := root z r hr le_rfl
  have hrad : (radical (x * y * z) : ℝ) ≤ ((z ^ r : ℕ) : ℝ) ^ (1 / (p : ℝ) + 1 / q + 1 / r) := by
    calc (radical (x * y * z) : ℝ) ≤ ((x * y * z : ℕ) : ℝ) := by
          exact_mod_cast radical_le (by positivity)
      _ = (x : ℝ) * y * z := by push_cast; ring
      _ ≤ ((z ^ r : ℕ) : ℝ) ^ (1 / (p : ℝ)) * ((z ^ r : ℕ) : ℝ) ^ (1 / (q : ℝ)) *
            ((z ^ r : ℕ) : ℝ) ^ (1 / (r : ℝ)) := by gcongr
      _ = ((z ^ r : ℕ) : ℝ) ^ (1 / (p : ℝ) + 1 / q + 1 / r) := by
          rw [Real.rpow_add hcpos, Real.rpow_add hcpos]
  have hμ0 : 0 ≤ (1 / (p : ℝ) + 1 / q + 1 / r) := by positivity
  have hexp : (1 / (p : ℝ) + 1 / q + 1 / r) * (1 + δ / 2) ≤ 1 - δ / 2 := by nlinarith
  have hradpow : (radical (x * y * z) : ℝ) ^ (1 + δ / 2) ≤ ((z ^ r : ℕ) : ℝ) ^ (1 - δ / 2) := by
    calc (radical (x * y * z) : ℝ) ^ (1 + δ / 2)
        ≤ (((z ^ r : ℕ) : ℝ) ^ (1 / (p : ℝ) + 1 / q + 1 / r)) ^ (1 + δ / 2) :=
          Real.rpow_le_rpow (by positivity) hrad (by positivity)
      _ = ((z ^ r : ℕ) : ℝ) ^ ((1 / (p : ℝ) + 1 / q + 1 / r) * (1 + δ / 2)) := by
          rw [← Real.rpow_mul hcpos.le]
      _ ≤ ((z ^ r : ℕ) : ℝ) ^ (1 - δ / 2) := Real.rpow_le_rpow_of_exponent_le hc1 hexp
  have hK0 : 0 < K := by
    by_contra hneg
    replace hneg := not_lt.mp hneg
    have : K * (radical (x * y * z) : ℝ) ^ (1 + δ / 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)
    linarith
  have hlt : ((z ^ r : ℕ) : ℝ) ^ (δ / 2) * ((z ^ r : ℕ) : ℝ) ^ (1 - δ / 2) <
      K * ((z ^ r : ℕ) : ℝ) ^ (1 - δ / 2) := by
    rw [← Real.rpow_add hcpos, show δ / 2 + (1 - δ / 2) = 1 by ring, Real.rpow_one]
    exact lt_of_lt_of_le key (mul_le_mul_of_nonneg_left hradpow hK0.le)
  have hsmall : ((z ^ r : ℕ) : ℝ) ^ (δ / 2) < K :=
    lt_of_mul_lt_mul_right hlt (Real.rpow_pos_of_pos hcpos _).le
  have hcK : ((z ^ r : ℕ) : ℝ) < K ^ (2 / δ) := by
    calc ((z ^ r : ℕ) : ℝ) = (((z ^ r : ℕ) : ℝ) ^ (δ / 2)) ^ (2 / δ) := by
          rw [← Real.rpow_mul hcpos.le, show δ / 2 * (2 / δ) = 1 by field_simp, Real.rpow_one]
      _ < K ^ (2 / δ) := Real.rpow_lt_rpow (by positivity) hsmall (by positivity)
  exact Nat.cast_le.mp (hcK.le.trans (Nat.le_ceil _))

/-! ## `1/p + 1/q + 1/r < 1` stays `41/42` below `1` -/

/-- For `0 < p ≤ q ≤ r` with `qr + pr + pq < pqr`: `42 (qr + pr + pq) ≤ 41 pqr`. On the abc row: the gap that makes
`fermat_catalan_bound` uniform over all exponents. -/
theorem sum_inv_le_of_lt_one_nat {p q r : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r)
    (h : q * r + p * r + p * q < p * q * r) : 42 * (q * r + p * r + p * q) ≤ 41 * (p * q * r) := by
  rcases Nat.lt_or_ge p 4 with hp4 | hp4
  · interval_cases p
    · nlinarith
    · rcases Nat.lt_or_ge q 5 with hq5 | hq5
      · interval_cases q <;> omega
      · nlinarith
    · rcases Nat.lt_or_ge q 4 with hq4 | hq4
      · interval_cases q; omega
      · nlinarith
  · nlinarith [Nat.mul_le_mul hpq hqr, Nat.mul_le_mul_left r hpq, Nat.mul_le_mul_right q hp4]

/-- For positive `p, q, r`: `1/p + 1/q + 1/r < 1` implies `1/p + 1/q + 1/r ≤ 41/42`. On the abc row: the uniform gap
for `fermat_catalan`. -/
theorem sum_inv_le {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : (1 / p + 1 / q + 1 / r : ℝ) < 1) : (1 / p + 1 / q + 1 / r : ℝ) ≤ 41 / 42 := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hN : q * r + p * r + p * q < p * q * r := by
    have : ((q * r + p * r + p * q : ℕ) : ℝ) < ((p * q * r : ℕ) : ℝ) := by
      push_cast
      have := h
      rw [div_add_div _ _ hp'.ne' hq'.ne', div_add_div _ _ (by positivity) hr'.ne',
        div_lt_one (by positivity)] at this
      linarith
    exact_mod_cast this
  have hM : 42 * (q * r + p * r + p * q) ≤ 41 * (p * q * r) := by
    rcases le_total p q with h1 | h1 <;> rcases le_total q r with h2 | h2 <;>
      rcases le_total p r with h3 | h3
    · exact sum_inv_le_of_lt_one_nat hp h1 h2 hN
    · exact sum_inv_le_of_lt_one_nat hp h1 h2 hN
    · have := sum_inv_le_of_lt_one_nat hp h3 h2 (by nlinarith); nlinarith
    · have := sum_inv_le_of_lt_one_nat hr h3 h1 (by nlinarith); nlinarith
    · have := sum_inv_le_of_lt_one_nat hq h1 h3 (by nlinarith); nlinarith
    · have := sum_inv_le_of_lt_one_nat hq h2 h3 (by nlinarith); nlinarith
    · have := sum_inv_le_of_lt_one_nat hr h2 h1 (by nlinarith); nlinarith
    · have := sum_inv_le_of_lt_one_nat hr h2 h1 (by nlinarith); nlinarith
  have : ((42 * (q * r + p * r + p * q) : ℕ) : ℝ) ≤ ((41 * (p * q * r) : ℕ) : ℝ) := by
    exact_mod_cast hM
  push_cast at this
  rw [div_add_div _ _ hp'.ne' hq'.ne', div_add_div _ _ (by positivity) hr'.ne',
    div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-! ## The row -/

/-- **Fermat–Catalan.** Finitely many triples `(x^p, y^q, z^r)` have `x^p + y^q = z^r` with `x, y` positive and
coprime, `p, q, r` positive and `1/p + 1/q + 1/r < 1`, over all exponents. On the abc row: `fermat_catalan_bound` at
`δ = 1/42`, by `sum_inv_le`. -/
theorem fermat_catalan :
    {t : ℕ × ℕ × ℕ | ∃ x y z p q r : ℕ, 0 < x ∧ 0 < y ∧ 0 < p ∧ 0 < q ∧ 0 < r ∧ Nat.Coprime x y ∧
      (1 / p + 1 / q + 1 / r : ℝ) < 1 ∧ x ^ p + y ^ q = z ^ r ∧ t = (x ^ p, y ^ q, z ^ r)}.Finite := by
  obtain ⟨C, hC⟩ := fermat_catalan_bound (δ := 1 / 42) (by norm_num)
  refine (Set.finite_Iic (C, C, C)).subset ?_
  rintro t ⟨x, y, z, p, q, r, hx, hy, hp, hq, hr, hxy, hμ, h, rfl⟩
  have hb := hC x y z p q r hx hy hp hq hr hxy (by have := sum_inv_le hp hq hr hμ; linarith) h
  simp only [Set.mem_Iic, Prod.mk_le_mk]
  omega

/-- **Fermat–Catalan at fixed exponents.** For positive `p, q, r` with `1/p + 1/q + 1/r < 1`, the equation
`x^p + y^q = z^r` has finitely many solutions in coprime positive `x, y`. On the abc row: `fermat_catalan_bound`. -/
theorem fermat_catalan_fixed {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hμ : (1 / p + 1 / q + 1 / r : ℝ) < 1) :
    {(x, y, z) : ℕ × ℕ × ℕ | 0 < x ∧ 0 < y ∧ Nat.Coprime x y ∧ x ^ p + y ^ q = z ^ r}.Finite := by
  obtain ⟨C, hC⟩ := fermat_catalan_bound (δ := 1 / 42) (by norm_num)
  refine (Set.finite_Iic (C, C, C)).subset ?_
  rintro ⟨x, y, z⟩ ⟨hx, hy, hxy, h⟩
  have hb := hC x y z p q r hx hy hp hq hr hxy (by have := sum_inv_le hp hq hr hμ; linarith) h
  have h1 : x ≤ x ^ p := Nat.le_self_pow hp.ne' x
  have h2 : y ≤ y ^ q := Nat.le_self_pow hq.ne' y
  have h3 : z ≤ z ^ r := Nat.le_self_pow hr.ne' z
  simp only [Set.mem_Iic, Prod.mk_le_mk]
  omega

/-- **Asymptotic Fermat.** There is `N` such that for every `n ≥ N`, `xⁿ + yⁿ = zⁿ` has no solution with `x, y`
positive and coprime. On the abc row: `fermat_catalan_bound` at `p = q = r = n ≥ 6`, `δ = 1/2`, against `2ⁿ ≤ zⁿ`. -/
theorem asymptotic_fermat : ∃ N : ℕ, ∀ n ≥ N, ∀ x y z : ℕ, 0 < x → 0 < y → Nat.Coprime x y →
    x ^ n + y ^ n ≠ z ^ n := by
  obtain ⟨C, hC⟩ := fermat_catalan_bound (δ := 1 / 2) (by norm_num)
  refine ⟨C + 6, fun n hn x y z hx hy hxy h => ?_⟩
  have hn0 : 0 < n := by omega
  have hμ : (1 / n + 1 / n + 1 / n : ℝ) ≤ 1 - 1 / 2 := by
    have h6 : (6 : ℝ) ≤ n := by exact_mod_cast (by omega : 6 ≤ n)
    rw [show (1 / n + 1 / n + 1 / n : ℝ) = 3 / n by ring, div_le_iff₀ (by positivity)]
    linarith
  have hb := hC x y z n n n hx hy hn0 hn0 hn0 hxy hμ h
  have hz : 2 ≤ z := by
    have h1 : x ^ n < z ^ n := by rw [← h]; exact Nat.lt_add_of_pos_right (pow_pos hy n)
    have := lt_of_pow_lt_pow_left₀ n (Nat.zero_le _) h1
    omega
  have h2 : 2 ^ n ≤ z ^ n := Nat.pow_le_pow_left hz n
  have h3 : n < 2 ^ n := Nat.lt_two_pow_self
  omega

end RH.AbcRow
