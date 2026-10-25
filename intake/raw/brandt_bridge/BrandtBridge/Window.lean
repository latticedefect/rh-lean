import Mathlib

/-!
# Work package O3: Dirichlet inversion is local to the window (statements fixed; proofs to fill)

The level's coefficients agree with `c · a_η(n)` below the window `N` (Deuring). The signal uses the Dirichlet
*inverse* (the coefficients of `1/L`). Dirichlet inversion at `n` uses only the coefficients at divisors of `n`, so the
inverses agree below `N` too, up to the scalar. This is the arithmetic half of the high clause (`brandt_high_bound`).

Items (LIVE_PROOF §7.10, O3.1–O3.2):
* `inverse_window`: if `a * a' = 1`, `b * b' = 1` (Dirichlet convolution) and `a n = c · b n` for `n < N`, then
  `a' n = c⁻¹ · b' n` for `n < N`.
* `inverse_window_bound_poly`: a polynomial bound on the inverse from a polynomial bound `C n^k` on the sequence and a
  lower bound `m` on `|a 1|`: `‖a' n‖ ≤ C' n^K` with `K = k + 2 + t`, `C/m < 2^t`. The exponent must depend on `C/m`:
  the first version of this package asked for `n^{k+2}` with `C'` free, which is false (`a = δ₁ + C δ₂` gives
  `a'(2^j) = (−C)^j`); the Sonnet pass caught it (2026-10-24). `inverse_window_bound_exp` is the explicit form and
  `inverse_window_bound_of_le` the `k + 2` case when `C ≤ m`.
-/

namespace BrandtBridge.Bridge.BrandtProbe.Window

open ArithmeticFunction

/-- **O3.1** Dirichlet inverses agree below the window, up to the scalar. -/
theorem inverse_window {a b a' b' : ArithmeticFunction ℂ} {c : ℂ} (hc : c ≠ 0)
    (ha : a * a' = 1) (hb : b * b' = 1) {N : ℕ} (hw : ∀ n, n < N → a n = c * b n) :
    ∀ n, n < N → a' n = c⁻¹ * b' n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · have h1 : (a * a') n = ∑ x ∈ n.divisorsAntidiagonal, a x.1 * a' x.2 := mul_apply
    have h2 : (b * b') n = ∑ x ∈ n.divisorsAntidiagonal, b x.1 * b' x.2 := mul_apply
    have h3 : ∑ x ∈ n.divisorsAntidiagonal, (c * b x.1) * (c⁻¹ * b' x.2)
        = ∑ x ∈ n.divisorsAntidiagonal, b x.1 * b' x.2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      field_simp
    have key : ∑ x ∈ n.divisorsAntidiagonal,
        (a x.1 * a' x.2 - (c * b x.1) * (c⁻¹ * b' x.2)) = 0 := by
      rw [Finset.sum_sub_distrib, h3, ← h1, ← h2, ha, hb, sub_self]
    have hmem : ((1, n) : ℕ × ℕ) ∈ n.divisorsAntidiagonal := by
      simp [Nat.mem_divisorsAntidiagonal, hpos.ne']
    rw [Finset.sum_eq_single ((1, n) : ℕ × ℕ)] at key
    · have ha1 : a 1 = c * b 1 := hw 1 (by omega)
      have ha1' : a 1 ≠ 0 := by
        intro h0
        have := congrArg (fun f : ArithmeticFunction ℂ => f 1) ha
        simp [mul_apply, h0] at this
      have : a 1 * (a' n - c⁻¹ * b' n) = 0 := by
        simp only at key
        rw [ha1] at key ⊢
        linear_combination key
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h ha1'
      · exact sub_eq_zero.mp h
    · intro x hx hne
      rw [Nat.mem_divisorsAntidiagonal] at hx
      obtain ⟨hx1, -⟩ := hx
      have hx1pos : 0 < x.1 := Nat.pos_of_ne_zero fun h => by simp [h] at hx1; omega
      have hx2pos : 0 < x.2 := Nat.pos_of_ne_zero fun h => by simp [h] at hx1; omega
      have hx1ne : x.1 ≠ 1 := by
        intro h
        apply hne
        ext
        · simpa using h
        · simp only; rw [h] at hx1; simpa using hx1
      have h2le : 2 ≤ x.1 := by omega
      have hlt : x.2 < n := by nlinarith
      have hle : x.1 ≤ n := by nlinarith
      rw [hw x.1 (by omega), ih x.2 hlt (by omega), sub_self]
    · intro h; exact absurd hmem h


/-- Pointwise inequality used in the induction for `inverse_window_bound_exp`. -/
lemma pt {k K : ℝ} (hK : k + 2 ≤ K) {d n : ℝ} (hd : 2 ≤ d) (hn : 0 ≤ n) :
    d ^ k * (n / d) ^ K * ((2:ℝ) ^ (K - k - 2) * d ^ 2) ≤ n ^ K := by
  have hd0 : 0 < d := by linarith
  have hs : 0 ≤ K - k - 2 := by linarith
  have h2d : (2:ℝ) ^ (K - k - 2) ≤ d ^ (K - k - 2) := Real.rpow_le_rpow (by norm_num) hd hs
  have hdK : d ^ K = d ^ k * d ^ (K - k - 2) * d ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add hd0, ← Real.rpow_add hd0]
    congr 1; ring
  have hdKpos : 0 < d ^ K := Real.rpow_pos_of_pos hd0 K
  rw [Real.div_rpow hn hd0.le]
  have hk0 : 0 < d ^ k := Real.rpow_pos_of_pos hd0 k
  have hs0 : 0 < d ^ (K - k - 2) := Real.rpow_pos_of_pos hd0 _
  have hnK : 0 ≤ n ^ K := Real.rpow_nonneg hn K
  calc d ^ k * (n ^ K / d ^ K) * ((2:ℝ) ^ (K - k - 2) * d ^ 2)
      ≤ d ^ k * (n ^ K / d ^ K) * (d ^ (K - k - 2) * d ^ 2) := by
        gcongr
    _ = n ^ K := by
        rw [hdK]; field_simp

/-- `∑_{d ∣ n, d > 1} d⁻² ≤ 1`. -/
lemma sumsq (n : ℕ) : ∑ i ∈ n.divisors.erase 1, (((i : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 := by
  calc ∑ i ∈ n.divisors.erase 1, (((i : ℕ) : ℝ) ^ 2)⁻¹
      ≤ ∑ i ∈ Finset.Ioo 1 (n + 1), (((i : ℕ) : ℝ) ^ 2)⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_Ioo] at hi ⊢
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hi.2.2) hi.2.1
          have : i ≠ 0 := fun h => by simp [h] at hi
          omega
        · intros; positivity
    _ ≤ 2 / ((1:ℕ) + 1 : ℝ) := sum_Ioo_inv_sq_le 1 (n + 1)
    _ = 1 := by norm_num

/-- **O3.2, provable form.** If `K ≥ k + 2` and `C / m ≤ 2 ^ (K - k - 2)` then `‖a' n‖ ≤ m⁻¹ n ^ K`.
The exponent must grow with `C / m`: see `inverse_window_bound` for why `k + 2` alone cannot work. -/
theorem inverse_window_bound_exp {a a' : ArithmeticFunction ℂ} (ha : a * a' = 1) {C k : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ n, ‖a n‖ ≤ C * (n : ℝ) ^ k) {m : ℝ} (hm : 0 < m)
    (h1 : m ≤ ‖a 1‖) {K : ℝ} (hK : k + 2 ≤ K) (hCm : C / m ≤ (2:ℝ) ^ (K - k - 2)) :
    ∀ n, ‖a' n‖ ≤ (1 / m) * (n : ℝ) ^ K := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hs2 : (0:ℝ) < (2:ℝ) ^ (K - k - 2) := Real.rpow_pos_of_pos (by norm_num) _
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp only [ArithmeticFunction.map_zero, norm_zero, Nat.cast_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
    · have h := congrArg (fun f : ArithmeticFunction ℂ => f 1) ha
      simp only [mul_apply, Nat.divisorsAntidiagonal_one, Finset.sum_singleton, one_one] at h
      have hn1 : ‖a 1‖ * ‖a' 1‖ = 1 := by rw [← norm_mul, h, norm_one]
      have : m * ‖a' 1‖ ≤ 1 := by
        rw [← hn1]; exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      simp only [Nat.cast_one, Real.one_rpow, mul_one]
      rw [le_div_iff₀ hm]; linarith
  · have hn0 : n ≠ 0 := by omega
    have hn1 : n ≠ 1 := by omega
    have h := congrArg (fun f : ArithmeticFunction ℂ => f n) ha
    simp only [mul_apply, one_apply_ne hn1] at h
    rw [Nat.sum_divisorsAntidiagonal (fun i j => a i * a' j)] at h
    have h' : a 1 * a' n = - ∑ i ∈ n.divisors.erase 1, a i * a' (n / i) := by
      rw [← Finset.add_sum_erase _ _ (Nat.one_mem_divisors.mpr hn0)] at h
      simp only [Nat.div_one] at h
      linear_combination h
    have hnorm : ‖a 1‖ * ‖a' n‖ ≤ (n : ℝ) ^ K := by
      rw [← norm_mul, h', norm_neg]
      calc ‖∑ i ∈ n.divisors.erase 1, a i * a' (n / i)‖
          ≤ ∑ i ∈ n.divisors.erase 1, ‖a i * a' (n / i)‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ n.divisors.erase 1,
              (C / m) * ((n : ℝ) ^ K / (2 ^ (K - k - 2))) * (((i : ℕ) : ℝ) ^ 2)⁻¹ := by
            apply Finset.sum_le_sum
            intro i hi
            simp only [Finset.mem_erase, Nat.mem_divisors] at hi
            obtain ⟨hi1, hidvd, -⟩ := hi
            have hi0 : i ≠ 0 := by rintro rfl; simp at hidvd; omega
            have hi2 : 2 ≤ i := by omega
            have hlt : n / i < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by omega)
            have ih' := ih (n / i) hlt
            have hcast : (((n / i : ℕ)) : ℝ) = (n : ℝ) / (i : ℝ) := Nat.cast_div hidvd (by exact_mod_cast hi0)
            rw [hcast] at ih'
            have hi2r : (2:ℝ) ≤ (i : ℝ) := by exact_mod_cast hi2
            have hpt := pt hK hi2r (Nat.cast_nonneg n)
            have hipos : (0:ℝ) < (i:ℝ) := by linarith
            rw [norm_mul]
            calc ‖a i‖ * ‖a' (n / i)‖
                ≤ (C * (i:ℝ) ^ k) * ((1 / m) * ((n:ℝ) / i) ^ K) :=
                  mul_le_mul (hbound i) ih' (norm_nonneg _) (by positivity)
              _ = (C / m) * ((i:ℝ) ^ k * ((n:ℝ) / i) ^ K) := by ring
              _ ≤ (C / m) * ((n : ℝ) ^ K / ((2:ℝ) ^ (K - k - 2) * (i:ℝ) ^ 2)) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  rw [le_div_iff₀ (by positivity)]; exact hpt
              _ = (C / m) * ((n : ℝ) ^ K / (2 ^ (K - k - 2))) * (((i : ℕ) : ℝ) ^ 2)⁻¹ := by
                  field_simp
        _ = (C / m) * ((n : ℝ) ^ K / (2 ^ (K - k - 2))) *
              ∑ i ∈ n.divisors.erase 1, (((i : ℕ) : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
        _ ≤ (C / m) * ((n : ℝ) ^ K / (2 ^ (K - k - 2))) * 1 := by
            apply mul_le_mul_of_nonneg_left (sumsq n)
            have : (0:ℝ) ≤ (n:ℝ) ^ K := Real.rpow_nonneg (Nat.cast_nonneg n) K
            positivity
        _ ≤ (n : ℝ) ^ K := by
            have hnK : (0:ℝ) ≤ (n:ℝ) ^ K := Real.rpow_nonneg (Nat.cast_nonneg n) K
            rw [mul_one, mul_div_assoc', div_le_iff₀ hs2]
            calc C / m * (n:ℝ) ^ K ≤ 2 ^ (K - k - 2) * (n:ℝ) ^ K :=
                  mul_le_mul_of_nonneg_right hCm hnK
              _ = _ := by ring
    have : m * ‖a' n‖ ≤ (n:ℝ) ^ K :=
      le_trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) hnorm
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hm]
    linarith

/-- **O3.2, polynomial form.** There is an exponent `K` (namely `k + 2 + t` with `t : ℕ`, `C / m < 2 ^ t`) and a
constant with `‖a' n‖ ≤ C' n ^ K`. -/
theorem inverse_window_bound_poly {a a' : ArithmeticFunction ℂ} (ha : a * a' = 1) {C k : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ n, ‖a n‖ ≤ C * (n : ℝ) ^ k) {m : ℝ} (hm : 0 < m) (h1 : m ≤ ‖a 1‖) :
    ∃ (K C' : ℝ), 0 ≤ C' ∧ ∀ n, ‖a' n‖ ≤ C' * (n : ℝ) ^ K := by
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (C / m) (one_lt_two : (1:ℝ) < 2)
  refine ⟨k + 2 + t, 1 / m, by positivity, ?_⟩
  refine inverse_window_bound_exp ha hC hbound hm h1 (by have : (0:ℝ) ≤ t := t.cast_nonneg; linarith) ?_
  have : k + 2 + (t:ℝ) - k - 2 = (t:ℝ) := by ring
  rw [this, Real.rpow_natCast]; exact ht.le

/-- **O3.2 with the stated exponent, when `C ≤ m`.** -/
theorem inverse_window_bound_of_le {a a' : ArithmeticFunction ℂ} (ha : a * a' = 1) {C k : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ n, ‖a n‖ ≤ C * (n : ℝ) ^ k) {m : ℝ} (hm : 0 < m) (h1 : m ≤ ‖a 1‖)
    (hCm : C ≤ m) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ n, ‖a' n‖ ≤ C' * (n : ℝ) ^ (k + 2) := by
  refine ⟨1 / m, by positivity, inverse_window_bound_exp ha hC hbound hm h1 le_rfl ?_⟩
  have : k + 2 - k - 2 = (0:ℝ) := by ring
  rw [this, Real.rpow_zero, div_le_one hm]; exact hCm

#print axioms inverse_window
#print axioms inverse_window_bound_exp
#print axioms inverse_window_bound_poly
#print axioms inverse_window_bound_of_le

end BrandtBridge.Bridge.BrandtProbe.Window
