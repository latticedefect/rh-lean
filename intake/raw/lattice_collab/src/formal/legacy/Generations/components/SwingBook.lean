import Mathlib

/-!
# Swing bookkeeping: from the compensated phase to a real prime partial sum

The compensated sieve phase `Φ̃_X(t) = compPhase X t` is the lens minus a real Dirichlet polynomial
over the integers `n ≤ X`, plus a small tail from the prime powers beyond `X`:

* `hasSum_factorPhase`: one Euler factor's phase is `Σ_{n ≥ 1} r^n sin(nℓt)/n` (the log series);
* `abs_factorPhase_sub_le`: truncating that series after `m` terms costs at most `r^{m+1}/(1-r)`;
* `compPhase_eq`: `Φ̃_X(t) = θ(t) - Σ_{n ≤ X} ã_n sin(t log n) - tailGap X t`, with
  `ã_n = (Λ(n) - 1) n^{-1/2} / log n`;
* `abs_tailGap_le`: `|tailGap X t| ≤ 4 (1 + log X)` (only prime powers `p^k > X`, `k ≥ 2`, remain);
* **`swing_partial_sum_le`**: a backward-swing bound `Φ̃_X(t₁) - Φ̃_X(t₂) ≤ K X^ε` gives the one-sided
  bound `Σ_{n ≤ x} ã_n (sin(t₂ log n) - sin(t₁ log n)) ≤ K' x^ε` for every real `x ≥ 1`.
-/

open Filter Topology

namespace Generations

/-! ### One Euler factor's phase as a power series -/

/-- **The log series of one Euler factor's phase**: `arg(1 - r e^{-iℓt}) = Σ_{n ≥ 1} r^n sin(nℓt)/n`. -/
theorem hasSum_factorPhase {r ℓ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    HasSum (fun n : ℕ => r ^ n * Real.sin (n * (ℓ * t)) / n) (factorPhase r ℓ t) := by
  set z : ℂ := (r : ℂ) * Complex.exp (((-(ℓ * t) : ℝ) : ℂ) * Complex.I) with hz
  have hnorm : ‖z‖ = r := by
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr0]
  have h := Complex.hasSum_im (Complex.hasSum_taylorSeries_neg_log (z := z) (by rw [hnorm]; exact hr1))
  have him : (-Complex.log (1 - z)).im = -factorPhase r ℓ t := by
    rw [Complex.neg_im, Complex.log_im, hz, arg_factor hr0 hr1 t]
  rw [him] at h
  have h2 := h.neg
  simp only [neg_neg] at h2
  convert h2 using 1
  funext n
  have hzn : z ^ n / n = ((r ^ n / n : ℝ) : ℂ) *
      Complex.exp (((-(n * (ℓ * t))) : ℝ) * Complex.I) := by
    rw [hz, mul_pow, ← Complex.exp_nat_mul]
    have : (n : ℂ) * ((((-(ℓ * t)) : ℝ) : ℂ) * Complex.I) =
        (((-(n * (ℓ * t))) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this]; push_cast; ring
  rw [hzn, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  ring

lemma abs_factor_term_le {r : ℝ} (hr0 : 0 ≤ r) (x : ℝ) (n : ℕ) :
    |r ^ n * Real.sin (n * x) / n| ≤ r ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg hr0 n), Nat.abs_cast]
  calc r ^ n * |Real.sin (n * x)| / n ≤ r ^ n * |Real.sin (n * x)| :=
        div_le_self (by positivity) hn1
    _ ≤ r ^ n * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (pow_nonneg hr0 n)
    _ = r ^ n := mul_one _

/-- **Truncation error of one factor's log series.** -/
theorem abs_factorPhase_sub_le {r ℓ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) (m : ℕ) :
    |factorPhase r ℓ t - ∑ n ∈ Finset.range (m + 1), r ^ n * Real.sin (n * (ℓ * t)) / n| ≤
      r ^ (m + 1) / (1 - r) := by
  have hs := hasSum_factorPhase (ℓ := ℓ) hr0 hr1 t
  have htail := (hasSum_nat_add_iff' (m + 1)).mpr hs
  have hg : HasSum (fun n : ℕ => r ^ (n + (m + 1))) (r ^ (m + 1) / (1 - r)) := by
    have := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (r ^ (m + 1))
    convert this using 1
    funext n; rw [pow_add]; ring
  rw [abs_le]
  constructor
  · have hle : ∀ n : ℕ, -r ^ (n + (m + 1)) ≤
        r ^ (n + (m + 1)) * Real.sin ((n + (m + 1) : ℕ) * (ℓ * t)) / (n + (m + 1) : ℕ) :=
      fun n => (abs_le.mp (abs_factor_term_le hr0 (ℓ * t) (n + (m + 1)))).1
    have := hasSum_le hle hg.neg htail
    linarith
  · have hle : ∀ n : ℕ,
        r ^ (n + (m + 1)) * Real.sin ((n + (m + 1) : ℕ) * (ℓ * t)) / (n + (m + 1) : ℕ) ≤
          r ^ (n + (m + 1)) :=
      fun n => (abs_le.mp (abs_factor_term_le hr0 (ℓ * t) (n + (m + 1)))).2
    exact hasSum_le hle htail hg

/-! ### The coefficients -/

/-- Real coefficients `ã_n = (Λ(n) - 1) n^{-1/2} / log n` for `n ≥ 2` (zero otherwise). -/
noncomputable def atil (n : ℕ) : ℝ :=
  if 2 ≤ n then ((ArithmeticFunction.vonMangoldt n : ℝ) - 1) / Real.log n * (n : ℝ) ^ (-(1 / 2 : ℝ))
  else 0

/-- Swing coefficients of the pair of heights `t₁, t₂`. -/
noncomputable def swingCoeff (t₁ t₂ : ℝ) (n : ℕ) : ℝ :=
  atil n * (Real.sin (t₂ * Real.log n) - Real.sin (t₁ * Real.log n))

lemma atil_eq (n : ℕ) :
    atil n = ((ArithmeticFunction.vonMangoldt n : ℝ) - 1) / Real.log n * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  unfold atil
  split_ifs with h
  · rfl
  · interval_cases n <;> simp

lemma sqrt_inv_eq_rpow (x : ℝ) (hx : 0 ≤ x) : (√x)⁻¹ = x ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hx]

/-- `n^{-(1/2+it)} = n^{-1/2} e^{-i t log n}` for `n ≥ 1`. -/
lemma natCast_cpow_critical {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (n : ℂ) ^ (-(1 / 2 + t * Complex.I)) =
      (((√(n : ℝ))⁻¹ : ℝ) : ℂ) * Complex.exp (((-(Real.log n * t)) : ℝ) * Complex.I) := by
  have hp0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt : (√(n : ℝ))⁻¹ = Real.exp (-(1 / 2) * Real.log n) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp0, ← Real.exp_neg]
    congr 1; ring
  rw [hsqrt, Complex.ofReal_exp, ← Complex.exp_add,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hp0.ne'),
    show (n : ℂ) = ((n : ℝ) : ℂ) by simp, ← Complex.ofReal_log hp0.le]
  congr 1; push_cast; ring

lemma cramerSum_im (X : ℕ) (t : ℝ) :
    (cramerSum X (1 / 2 + t * Complex.I)).im =
      -∑ n ∈ Finset.Icc 2 X, (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin (t * Real.log n) / Real.log n := by
  unfold cramerSum
  rw [Complex.im_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hn0 : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
  rw [natCast_cpow_critical hn0 t, Complex.div_ofReal_im, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im, sqrt_inv_eq_rpow _ (Nat.cast_nonneg n), Real.sin_neg]
  ring_nf

/-! ### Prime-power regrouping and the tail -/

/-- The prime powers `p^k > X` (`p ≤ X`) that the Euler half carries beyond the Dirichlet polynomial. -/
noncomputable def tailGap (X : ℕ) (t : ℝ) : ℝ :=
  primePhase X t - ∑ n ∈ Finset.Icc 1 X,
    (ArithmeticFunction.vonMangoldt n : ℝ) / Real.log n * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      Real.sin (t * Real.log n)

lemma lam_sum_regroup (X : ℕ) (t : ℝ) :
    ∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.vonMangoldt n : ℝ) / Real.log n *
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin (t * Real.log n) =
      ∑ p ∈ primesTo X, ∑ n ∈ Finset.range (Nat.log p X + 1),
        (√(p : ℝ))⁻¹ ^ n * Real.sin (n * (Real.log p * t)) / n := by
  set g : ℕ → ℝ := fun n => (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin (t * Real.log n) / Real.log n
  have hL : ∀ n, (ArithmeticFunction.vonMangoldt n : ℝ) / Real.log n * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      Real.sin (t * Real.log n) = (ArithmeticFunction.vonMangoldt n : ℝ) * g n := by
    intro n; simp only [g]; ring
  simp_rw [hL]
  have hc := sum_vonMangoldt_eq X (fun n => (g n : ℂ))
  have hc' : ((∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.vonMangoldt n : ℝ) * g n : ℝ) : ℂ) =
      ((∑ p ∈ primesTo X, ∑ k ∈ Finset.range (Nat.log p X), Real.log p * g (p ^ (k + 1)) : ℝ) : ℂ) := by
    push_cast; simpa [vonM] using hc
  rw [Complex.ofReal_injective hc']
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hpp : p.Prime := (Finset.mem_filter.mp hp).2
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hlogp : Real.log p ≠ 0 := (Real.log_pos hp1).ne'
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, Real.sin_zero, mul_zero, zero_div, add_zero]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [g]
  have hpow : (((p ^ (k + 1) : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) = (√(p : ℝ))⁻¹ ^ (k + 1) := by
    rw [sqrt_inv_eq_rpow _ hp0.le, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hp0.le, ← Real.rpow_mul hp0.le]
    congr 1; ring
  have hlog : Real.log ((p ^ (k + 1) : ℕ) : ℝ) = (k + 1 : ℕ) * Real.log p := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [hpow, hlog]
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- The tail as a sum of per-prime truncation errors. -/
lemma tailGap_eq (X : ℕ) (t : ℝ) :
    tailGap X t = ∑ p ∈ primesTo X, (factorPhase (√(p : ℝ))⁻¹ (Real.log p) t -
      ∑ n ∈ Finset.range (Nat.log p X + 1),
        (√(p : ℝ))⁻¹ ^ n * Real.sin (n * (Real.log p * t)) / n) := by
  rw [tailGap, lam_sum_regroup, Finset.sum_sub_distrib]
  rfl

/-- **The tail beyond `X` is logarithmic.** -/
theorem abs_tailGap_le (X : ℕ) (t : ℝ) : |tailGap X t| ≤ 4 * (1 + Real.log X) := by
  rw [tailGap_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ p ∈ primesTo X, |factorPhase (√(p : ℝ))⁻¹ (Real.log p) t -
      ∑ n ∈ Finset.range (Nat.log p X + 1),
        (√(p : ℝ))⁻¹ ^ n * Real.sin (n * (Real.log p * t)) / n| ≤ 4 * (1 / (p : ℝ)) := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hpX : p ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    set r := (√(p : ℝ))⁻¹ with hr
    have hr0 : 0 ≤ r := prime_r_nonneg
    have hr1 : r < 1 := prime_r_lt_one hpp
    have hsq : (4 / 3 : ℝ) ≤ √(p : ℝ) := by
      rw [show (4 / 3 : ℝ) = √((4 / 3) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hr34 : r ≤ 3 / 4 := by
      rw [hr]; calc (√(p : ℝ))⁻¹ ≤ (4 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsq
        _ = 3 / 4 := by norm_num
    have hm : 1 ≤ Nat.log p X := Nat.log_pos hpp.one_lt hpX
    have h1 := abs_factorPhase_sub_le (ℓ := Real.log p) hr0 hr1 t (Nat.log p X)
    have hpow : r ^ (Nat.log p X + 1) ≤ r ^ 2 :=
      pow_le_pow_of_le_one hr0 hr1.le (by omega)
    have hr2 : r ^ 2 = 1 / (p : ℝ) := by
      rw [hr, inv_pow, Real.sq_sqrt hp0.le, one_div]
    calc _ ≤ r ^ (Nat.log p X + 1) / (1 - r) := h1
      _ ≤ r ^ 2 / (1 / 4) := by
          apply div_le_div₀ (by positivity) hpow (by norm_num) (by linarith)
      _ = 4 * (1 / (p : ℝ)) := by rw [hr2]; ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine le_trans ?_ (sum_inv_le_one_add_log X)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => by positivity)
  intro p hp
  have hpp : p.Prime := (Finset.mem_filter.mp hp).2
  have hpX : p ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
  exact Finset.mem_Icc.mpr ⟨hpp.one_lt.le, hpX⟩

/-! ### The compensated phase as lens minus a real Dirichlet polynomial -/

/-- **`Φ̃_X(t) = θ(t) - Σ_{n ≤ X} ã_n sin(t log n) - tailGap X t`.** -/
theorem compPhase_eq (X : ℕ) (t : ℝ) :
    compPhase X t = rsTheta t - ∑ n ∈ Finset.Icc 1 X, atil n * Real.sin (t * Real.log n) -
      tailGap X t := by
  have hP : primePhase X t = ∑ n ∈ Finset.Icc 1 X,
      (ArithmeticFunction.vonMangoldt n : ℝ) / Real.log n * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        Real.sin (t * Real.log n) + tailGap X t := by
    rw [tailGap]; ring
  have hA : ∑ n ∈ Finset.Icc 1 X, atil n * Real.sin (t * Real.log n) =
      ∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.vonMangoldt n : ℝ) / Real.log n *
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin (t * Real.log n) -
      ∑ n ∈ Finset.Icc 2 X, (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin (t * Real.log n) / Real.log n := by
    have hsplit : ∑ n ∈ Finset.Icc 1 X, (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin (t * Real.log n) /
        Real.log n = ∑ n ∈ Finset.Icc 2 X, (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin (t * Real.log n) /
        Real.log n := by
      rcases Nat.eq_zero_or_pos X with rfl | hX
      · simp
      rw [← Finset.add_sum_Ioc_eq_sum_Icc (by omega : 1 ≤ X)]
      simp only [Nat.cast_one, Real.log_one, div_zero, zero_add]
      rfl
    rw [← hsplit, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [atil_eq]; ring
  rw [compPhase, zetaSievePhase, cramerSum_im, hP, hA]
  ring

/-! ### Backward swing ⇒ one-sided prime partial sum -/

lemma one_add_log_le_rpow {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : 1 ≤ x) :
    1 + Real.log x ≤ (1 + 1 / ε) * x ^ ε := by
  have h1 : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div (by linarith) hε
  have h2 : 1 ≤ x ^ ε := Real.one_le_rpow hx hε.le
  have : x ^ ε / ε = 1 / ε * x ^ ε := by ring
  nlinarith

/-- **Backward swing ⇒ one-sided prime sum bound.** If the compensated phase never falls by more
than `K X^ε` from height `t₁` to height `t₂` (at all late depths), then the real partial sums
`Σ_{n ≤ x} ã_n (sin(t₂ log n) - sin(t₁ log n))` are bounded above by `K' x^ε` for every `x ≥ 1`. -/
theorem swing_partial_sum_le {t₁ t₂ ε K : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ X : ℕ in atTop, compPhase X t₁ - compPhase X t₂ ≤ K * (X : ℝ) ^ ε) :
    ∃ K' : ℝ, ∀ x : ℝ, 1 ≤ x → ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, swingCoeff t₁ t₂ n ≤ K' * x ^ ε := by
  set S : ℕ → ℝ := fun X => ∑ n ∈ Finset.Icc 1 X, swingCoeff t₁ t₂ n with hS
  have hSeq : ∀ X, S X = (compPhase X t₁ - compPhase X t₂) - (rsTheta t₁ - rsTheta t₂) +
      tailGap X t₁ - tailGap X t₂ := by
    intro X
    rw [compPhase_eq, compPhase_eq]
    simp only [hS, swingCoeff, mul_sub, Finset.sum_sub_distrib]
    ring
  set c := |rsTheta t₁ - rsTheta t₂|
  set C₁ := |K| + c + 8 * (1 + 1 / ε) with hC₁
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hlate : ∀ X : ℕ, max N 1 ≤ X → S X ≤ C₁ * (X : ℝ) ^ ε := by
    intro X hX
    have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast le_of_max_le_right hX
    have hpow : 1 ≤ (X : ℝ) ^ ε := Real.one_le_rpow hX1 hε.le
    have hlog := one_add_log_le_rpow hε hX1
    have hK : K * (X : ℝ) ^ ε ≤ |K| * (X : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    have hg1 := abs_tailGap_le X t₁
    have hg2 := abs_tailGap_le X t₂
    have hc : -(rsTheta t₁ - rsTheta t₂) ≤ c * (X : ℝ) ^ ε := by
      have : -(rsTheta t₁ - rsTheta t₂) ≤ c := neg_le_abs _
      nlinarith [abs_nonneg (rsTheta t₁ - rsTheta t₂)]
    rw [hSeq X]
    have hb := hN X (le_of_max_le_left hX)
    have ht1 := (abs_le.mp hg1).2
    have ht2 := (abs_le.mp hg2).1
    rw [hC₁]
    nlinarith
  set M := ∑ X ∈ Finset.range (max N 1), |S X|
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hC₀ : 0 ≤ C₁ := by positivity
  refine ⟨C₁ + M, fun x hx => ?_⟩
  have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hflx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hfl1r : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hfl1
  have hpowle : (⌊x⌋₊ : ℝ) ^ ε ≤ x ^ ε := Real.rpow_le_rpow (by positivity) hflx hε.le
  have hpow1 : 1 ≤ (⌊x⌋₊ : ℝ) ^ ε := Real.one_le_rpow hfl1r hε.le
  have hnat : S ⌊x⌋₊ ≤ (C₁ + M) * (⌊x⌋₊ : ℝ) ^ ε := by
    by_cases hlt : ⌊x⌋₊ < max N 1
    · have hle : |S ⌊x⌋₊| ≤ M :=
        Finset.single_le_sum (f := fun X => |S X|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.mpr hlt)
      have := le_abs_self (S ⌊x⌋₊)
      nlinarith
    · have := hlate ⌊x⌋₊ (not_lt.mp hlt)
      nlinarith
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, swingCoeff t₁ t₂ n = S ⌊x⌋₊ := rfl
    _ ≤ (C₁ + M) * (⌊x⌋₊ : ℝ) ^ ε := hnat
    _ ≤ (C₁ + M) * x ^ ε := mul_le_mul_of_nonneg_left hpowle (by positivity)

end Generations
