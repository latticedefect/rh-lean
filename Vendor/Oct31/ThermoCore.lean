-- VENDORED from intake/raw/plans_2026-10-31/thermo_47/Core.lean@029fda21 (whole file; commit 029fda21, Thermo47 core: Ihara / photon-gap block and numerology): the module laid out at Gate A as Plans.Oct31.ThermoCore, minus the
-- declarations frozen in ['Def_RH_Lattice_ThermoCore'], namespaces {'RH.Plans.GoldenDigamma': 'RH.GoldenDigamma', 'RH.Plans.Hammer.WeilCohnElkies': 'RH.Hammer.WeilCohnElkies'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit40. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_Lattice_ThermoCore

/-!
# thermo_47 / Core: the forced integer and algebraic core of the 47 / phase-closure material

Sources: `19_thermal_47_rides_eisenstein_spine.sage` (Parts A, B), `33_rh_as_phase_transition_closure.sage` (Parts 1, 2).
Everything here is elementary: Lucas numbers, Chebyshev doubling, the Ihara amplitude quadratic `q u² − λ u + 1`.
-/

namespace Thermo47

open Real

/-! ### Lucas numbers and the Chebyshev-doubling orbit `3 → 7 → 47 → 2207` -/







theorem cheb3_values_vendored : cheb 3 0 = 3 ∧ cheb 3 1 = 7 ∧ cheb 3 2 = 47 ∧ cheb 3 3 = 2207 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

theorem lucas_values_vendored : lucas 2 = 3 ∧ lucas 4 = 7 ∧ lucas 8 = 47 ∧ lucas 16 = 2207 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Binet for Lucas numbers: `L_n = φⁿ + ψⁿ`. -/
theorem lucas_binet_vendored (n : ℕ) :
    (lucas n : ℝ) = goldenRatio ^ n + goldenConj ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas]
  | one => simp [lucas, goldenRatio_add_goldenConj]
  | more n h1 h2 =>
    have e1 : goldenRatio ^ (n + 2) = goldenRatio ^ (n + 1) + goldenRatio ^ n := by
      rw [pow_add, pow_add, goldenRatio_sq]; ring
    have e2 : goldenConj ^ (n + 2) = goldenConj ^ (n + 1) + goldenConj ^ n := by
      rw [pow_add, pow_add, goldenConj_sq]; ring
    simp only [lucas, Int.cast_add]
    rw [h2, h1, e1, e2]; ring

/-- The orbit is the Lucas sequence at powers of two: `cheb 3 k = L_{2^{k+1}}`. -/
theorem cheb3_eq_lucas_vendored (k : ℕ) : cheb 3 k = lucas (2 ^ (k + 1)) := by
  have key : ∀ k : ℕ, (cheb 3 k : ℝ) = goldenRatio ^ (2 ^ (k + 1)) + goldenConj ^ (2 ^ (k + 1)) := by
    intro k
    induction k with
    | zero =>
      simp only [cheb, zero_add, pow_one]
      have : goldenRatio ^ 2 + goldenConj ^ 2 = 3 := by
        rw [goldenRatio_sq, goldenConj_sq]; have := goldenRatio_add_goldenConj; linarith
      push_cast; linarith
    | succ k ih =>
      simp only [cheb]
      push_cast
      rw [ih]
      have hev : Even (2 ^ (k + 1)) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
      have hm : (goldenRatio * goldenConj) ^ (2 ^ (k + 1)) = 1 := by
        rw [goldenRatio_mul_goldenConj]; exact hev.neg_one_pow
      rw [mul_pow] at hm
      have : (2 : ℕ) ^ (k + 1 + 1) = 2 ^ (k + 1) * 2 := by ring
      rw [this, pow_mul, pow_mul]
      linear_combination 2 * hm
  have := key k
  rw [← lucas_binet_vendored] at this
  exact_mod_cast this

/-- Real form: `47 = φ⁸ + φ⁻⁸`, and generally the orbit is `φ^{2^{k+1}} + φ^{-2^{k+1}}`. -/
theorem cheb3_eq_phi_add_inv_vendored (k : ℕ) :
    (cheb 3 k : ℝ) = goldenRatio ^ (2 ^ (k + 1)) + (goldenRatio ^ (2 ^ (k + 1)))⁻¹ := by
  rw [cheb3_eq_lucas_vendored, lucas_binet_vendored]
  have hev : Even (2 ^ (k + 1)) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
  have h1 : goldenConj ^ (2 ^ (k + 1)) = (goldenRatio ^ (2 ^ (k + 1)))⁻¹ := by
    have hm : (goldenRatio * goldenConj) ^ (2 ^ (k + 1)) = 1 := by
      rw [goldenRatio_mul_goldenConj]; exact hev.neg_one_pow
    rw [mul_pow] at hm
    have hne : goldenRatio ^ (2 ^ (k + 1)) ≠ 0 := pow_ne_zero _ goldenRatio_ne_zero
    exact eq_inv_of_mul_eq_one_right hm
  rw [h1]

theorem forty_seven_golden_vendored : (47 : ℝ) = goldenRatio ^ 8 + (goldenRatio ^ 8)⁻¹ := by
  have := cheb3_eq_phi_add_inv_vendored 2
  norm_num [cheb] at this
  exact this

/-- `L_n² − 5 F_n² = 4 (−1)ⁿ`. -/
theorem lucas_sq_sub_vendored (n : ℕ) : (lucas n) ^ 2 - 5 * (Nat.fib n : ℤ) ^ 2 = 4 * (-1) ^ n := by
  have h : (((lucas n) ^ 2 - 5 * (Nat.fib n : ℤ) ^ 2 : ℤ) : ℝ) = ((4 * (-1) ^ n : ℤ) : ℝ) := by
    push_cast
    rw [lucas_binet_vendored, Real.coe_fib_eq]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hm : (goldenRatio * goldenConj) ^ n = (-1) ^ n := by rw [goldenRatio_mul_goldenConj]
    rw [mul_pow] at hm
    have h5' : (Real.sqrt 5) ≠ 0 := by positivity
    field_simp
    rw [h5]
    nlinarith [hm]
  exact_mod_cast h

/-- At even index: `L_n² − 4 = 5 F_n²`; so along the orbit `λ_k² − 4 = 5 F_{2^{k+1}}²`
(discriminants `5, 45, 2205, 4870845`, conductors `F = 1, 3, 21, 987`). -/
theorem cheb3_disc_vendored (k : ℕ) : (cheb 3 k) ^ 2 - 4 = 5 * (Nat.fib (2 ^ (k + 1)) : ℤ) ^ 2 := by
  have h := lucas_sq_sub_vendored (2 ^ (k + 1))
  have hev : Even (2 ^ (k + 1)) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
  rw [hev.neg_one_pow] at h
  rw [cheb3_eq_lucas_vendored]; linarith

theorem cheb3_disc_values_vendored :
    (3 : ℤ) ^ 2 - 4 = 5 * 1 ^ 2 ∧ (7 : ℤ) ^ 2 - 4 = 5 * 3 ^ 2 ∧ (47 : ℤ) ^ 2 - 4 = 5 * 21 ^ 2 ∧
      (2207 : ℤ) ^ 2 - 4 = 5 * 987 ^ 2 := by norm_num

theorem fib_values_vendored : Nat.fib 2 = 1 ∧ Nat.fib 4 = 3 ∧ Nat.fib 8 = 21 ∧ Nat.fib 16 = 987 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- The orbit stays strictly above `2` and strictly increases (it never enters `[-2,2]`, the
Ramanujan/closure interval of the normalised eigenvalue). -/
theorem cheb_gt_two_vendored {c : ℤ} (hc : 2 < c) (k : ℕ) : 2 < cheb c k ∧ cheb c k < cheb c (k + 1) := by
  have step : ∀ x : ℤ, 2 < x → 2 < x ^ 2 - 2 ∧ x < x ^ 2 - 2 := by
    intro x hx; constructor <;> nlinarith
  induction k with
  | zero => exact ⟨hc, (step c hc).2⟩
  | succ k ih =>
    have h2 : 2 < cheb c (k + 1) := (step _ ih.1).1
    exact ⟨h2, (step _ h2).2⟩

/-! ### The integer arithmetic of the sources (receipt 19 Part B, receipt 33 Part 2) -/

theorem forty_seven_cubic_vendored : (47 : ℕ) = 4 * 12 - 1 := by norm_num
theorem forty_seven_prime_vendored : Nat.Prime 47 := by norm_num
theorem phase_cycle_vendored : (143 : ℕ) = 12 ^ 2 - 1 ∧ (143 : ℕ) = 11 * 13 := by norm_num
theorem photon_closure_vendored : Nat.lcm 3 143 = 429 ∧ Nat.gcd 3 143 = 1 ∧ 429 = 3 * 143 := by
  refine ⟨by decide, by decide, by norm_num⟩
theorem electron_short_vendored : (428 : ℕ) = 429 - 1 ∧ (428 : ℕ) = 4 * 107 := by norm_num
/-- `47`'s relation to the photon number: `429 = 9·47 + 6`; recorded as arithmetic only. -/
theorem lcm_general_vendored (a b : ℕ) (h : Nat.Coprime a b) : Nat.lcm a b = a * b := h.lcm_eq_mul

/-! ### The Ihara amplitude quadratic `q u² − λ u + 1 = 0` -/

/-- **Closed (matter) regime.** `λ² < 4q` ⇒ every complex root has `q‖u‖² = 1`, i.e. `‖u‖ = 1/√q`. -/
theorem ihara_closed_vendored {q lam : ℝ} (hq : 0 < q) (hl : lam ^ 2 < 4 * q) {u : ℂ}
    (hu : (q : ℂ) * u ^ 2 - (lam : ℂ) * u + 1 = 0) : q * ‖u‖ ^ 2 = 1 := by
  have hre := congrArg Complex.re hu
  have him := congrArg Complex.im hu
  simp [pow_two] at hre him
  rw [Complex.sq_norm, Complex.normSq_apply]
  by_cases hb : u.im = 0
  · exfalso
    rw [hb] at hre
    nlinarith [sq_nonneg (2 * q * u.re - lam)]
  · have h2 : 2 * q * u.re = lam := by
      have : u.im * (2 * q * u.re - lam) = 0 := by nlinarith [him]
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hb
      · linarith
    subst h2
    linear_combination (-1) * hre

theorem ihara_closed_norm_vendored {q lam : ℝ} (hq : 0 < q) (hl : lam ^ 2 < 4 * q) {u : ℂ}
    (hu : (q : ℂ) * u ^ 2 - (lam : ℂ) * u + 1 = 0) : ‖u‖ = 1 / Real.sqrt q := by
  have h := ihara_closed_vendored hq hl hu
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hn : 0 ≤ ‖u‖ := norm_nonneg _
  rw [eq_div_iff hs.ne']
  have : (‖u‖ * Real.sqrt q) ^ 2 = 1 := by
    rw [mul_pow, Real.sq_sqrt hq.le]; linarith
  nlinarith [mul_nonneg hn hs.le, sq_nonneg (‖u‖ * Real.sqrt q - 1), sq_nonneg (‖u‖ * Real.sqrt q + 1)]

/-- **Photon regime.** `λ = q + 1` ⇒ the roots are exactly `1` and `1/q` (real). -/
theorem ihara_photon_vendored {q : ℝ} (hq : q ≠ 0) (u : ℂ) :
    (q : ℂ) * u ^ 2 - ((q + 1 : ℝ) : ℂ) * u + 1 = 0 ↔ u = 1 ∨ u = ((1 / q : ℝ) : ℂ) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have : (q : ℂ) * u ^ 2 - ((q + 1 : ℝ) : ℂ) * u + 1 = (u - 1) * ((q : ℂ) * u - 1) := by
    push_cast; ring
  rw [this, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right; push_cast; field_simp; linear_combination h
  · rintro (h | h)
    · exact Or.inl h
    · right; rw [h]; push_cast; field_simp

/-- **Open (propagating) regime.** `λ² > 4q` ⇒ there are real roots. -/
theorem ihara_open_vendored {q lam : ℝ} (hq : 0 < q) (hl : 4 * q < lam ^ 2) :
    ∃ r : ℝ, q * r ^ 2 - lam * r + 1 = 0 := by
  refine ⟨(lam + Real.sqrt (lam ^ 2 - 4 * q)) / (2 * q), ?_⟩
  have hs : Real.sqrt (lam ^ 2 - 4 * q) ^ 2 = lam ^ 2 - 4 * q := Real.sq_sqrt (by linarith)
  have h2q : (2 * q) ≠ 0 := by positivity
  have : q * ((lam + Real.sqrt (lam ^ 2 - 4 * q)) / (2 * q)) ^ 2 - lam * ((lam + Real.sqrt (lam ^ 2 - 4 * q)) / (2 * q)) + 1
      = ((Real.sqrt (lam ^ 2 - 4 * q)) ^ 2 - (lam ^ 2 - 4 * q)) / (4 * q) := by
    field_simp; ring
  rw [this, hs]; simp

/-- The gap between the photon eigenvalue and the Ramanujan edge: `(q+1) − 2√q = (√q − 1)²` (the Yang–Mills
"mass gap" `Δ(q)` of the source), strictly positive for `q ≠ 1`. -/
theorem photon_gap_vendored {q : ℝ} (hq : 0 ≤ q) : (q + 1) - 2 * Real.sqrt q = (Real.sqrt q - 1) ^ 2 := by
  have := Real.sq_sqrt hq
  nlinarith [this]

theorem photon_gap_pos_vendored {q : ℝ} (hq : 0 < q) (h1 : q ≠ 1) : 0 < (q + 1) - 2 * Real.sqrt q := by
  rw [photon_gap_vendored hq.le]
  have : Real.sqrt q ≠ 1 := by
    intro h; apply h1; have := Real.sq_sqrt hq.le; rw [h] at this; linarith
  positivity

/-- Integer form of the dichotomy (source `YangMills/MassGapPositivityInteger`): `(q+1)² > 4q` iff `q ≠ 1`. -/
theorem photon_gap_int_vendored (q : ℤ) : 4 * q < (q + 1) ^ 2 ↔ q ≠ 1 := by
  constructor
  · intro h h1; subst h1; norm_num at h
  · intro h
    have : 0 < (q - 1) ^ 2 := by
      have : q - 1 ≠ 0 := sub_ne_zero.mpr h
      positivity
    nlinarith

/-! ### From `u` to `s` via `u = q^{-s}` -/

theorem norm_q_cpow_neg_vendored {q : ℝ} (hq : 0 < q) (s : ℂ) :
    ‖((q : ℂ)) ^ (-s)‖ = q ^ (-s.re) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq]; simp

/-- For `q > 1`: `‖q^{-s}‖ = 1/√q` iff `Re s = 1/2`. -/
theorem norm_eq_inv_sqrt_iff_vendored {q : ℝ} (hq : 1 < q) (s : ℂ) :
    ‖((q : ℂ)) ^ (-s)‖ = 1 / Real.sqrt q ↔ s.re = 1 / 2 := by
  have hq0 : 0 < q := by linarith
  rw [norm_q_cpow_neg_vendored hq0]
  have : 1 / Real.sqrt q = q ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hq0.le, one_div]
  rw [this]
  constructor
  · intro h
    have := (Real.rpow_right_inj hq0 hq.ne').mp h
    linarith
  · intro h; rw [h]

/-- For `q>1`: `‖q^{-s}‖ = 1` iff `Re s = 0`; `‖q^{-s}‖ = 1/q` iff `Re s = 1` (the photon roots `1`, `1/q`). -/
theorem norm_eq_one_iff_vendored {q : ℝ} (hq : 1 < q) (s : ℂ) : ‖((q : ℂ)) ^ (-s)‖ = 1 ↔ s.re = 0 := by
  have hq0 : 0 < q := by linarith
  rw [norm_q_cpow_neg_vendored hq0]
  constructor
  · intro h
    have h2 : q ^ (-s.re) = q ^ (0 : ℝ) := by rw [h, Real.rpow_zero]
    have := (Real.rpow_right_inj hq0 hq.ne').mp h2
    linarith
  · intro h; rw [h]; simp

/-! ### Normalised power sums: where `λ ↦ λ² − 2` is exact, and why the orbit is not a Hecke-prime sequence -/

/-- `g(t) = t + 1/t` is injective on `t > 1`. -/
theorem inv_add_inj_vendored {t s : ℝ} (ht : 1 < t) (hs : 1 < s) (h : t + t⁻¹ = s + s⁻¹) : t = s := by
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  field_simp at h
  have : (t - s) * (t * s - 1) = 0 := by nlinarith [h]
  rcases mul_eq_zero.mp this with h1 | h1
  · linarith
  · nlinarith

/-- Exact doubling for the *normalised* power sums: with `a(e) = x^e + x^{-e}`, `a(2e) = a(e)² − 2`. -/
theorem normalised_doubling_vendored (x : ℝ) (hx : x ≠ 0) (e : ℕ) :
    x ^ (2 * e) + (x ^ (2 * e))⁻¹ = (x ^ e + (x ^ e)⁻¹) ^ 2 - 2 := by
  have : x ^ e ≠ 0 := pow_ne_zero _ hx
  rw [pow_mul']
  field_simp
  ring




theorem photonNorm_eq_vendored (ℓ e : ℕ) (hℓ : 0 < ℓ) :
    photonNorm ℓ e = (Real.sqrt ℓ) ^ e + ((Real.sqrt ℓ) ^ e)⁻¹ := by
  unfold photonNorm
  have hs : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr (by exact_mod_cast hℓ)
  have h2 : (ℓ : ℝ) ^ e = ((Real.sqrt ℓ) ^ e) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by positivity)]
  have : (Real.sqrt ℓ) ^ e ≠ 0 := pow_ne_zero _ hs.ne'
  rw [h2]; field_simp

/-- **The `λ ↦ λ² − 2` clock is exact for the normalised photon eigenvalue at the powers `e = 2^k`.** -/
theorem photonNorm_doubling_vendored (ℓ e : ℕ) (hℓ : 0 < ℓ) :
    photonNorm ℓ (2 * e) = (photonNorm ℓ e) ^ 2 - 2 := by
  have hs : Real.sqrt ℓ ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hℓ)).ne'
  rw [photonNorm_eq_vendored ℓ _ hℓ, photonNorm_eq_vendored ℓ _ hℓ]
  exact normalised_doubling_vendored _ hs e

/-- ... but its starting value for an integer prime-level `ℓ` is `(ℓ+1)/√ℓ`, never the orbit's `3`. -/
theorem photonNorm_one_ne_three_vendored (ℓ : ℕ) : photonNorm ℓ 1 ≠ 3 := by
  intro h
  unfold photonNorm at h
  simp only [pow_one] at h
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp at h
  · have hs : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr (by exact_mod_cast hℓ)
    rw [div_eq_iff hs.ne'] at h
    have h2 : ((ℓ : ℝ) + 1) ^ 2 = 9 * ℓ := by
      have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) ℓ)
      nlinarith [h, this]
    have h3 : ((ℓ : ℤ)) ^ 2 + 1 = 7 * ℓ := by
      have : ((ℓ : ℝ)) ^ 2 + 1 = 7 * ℓ := by nlinarith [h2]
      exact_mod_cast this
    have : (ℓ : ℤ) ≤ 6 ∨ 7 ≤ (ℓ : ℤ) := by omega
    rcases this with h4 | h4
    · have : (0 : ℤ) ≤ ℓ := by positivity
      interval_cases (ℓ : ℤ) <;> omega
    · nlinarith

/-- **Connection test, normalised form.** For no natural `ℓ` and no `k` is the normalised photon eigenvalue of
`P_{2^k}(ℓ)` equal to the `k`-th term of the orbit `3 → 7 → 47 → 2207`. (They agree only for `ℓ = φ⁴`, which is irrational.) -/
theorem orbit_ne_photonNorm_vendored (ℓ k : ℕ) : photonNorm ℓ (2 ^ k) ≠ (cheb 3 k : ℝ) := by
  intro h
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · have h1 := (cheb_gt_two_vendored (c := 3) (by norm_num) k).1
    have : (2 : ℝ) < cheb 3 k := by exact_mod_cast h1
    simp [photonNorm] at h
    linarith
  rcases Nat.lt_or_ge ℓ 2 with hl | hl
  · have : ℓ = 1 := by omega
    subst this
    have h1 := (cheb_gt_two_vendored (c := 3) (by norm_num) k).1
    have : (2 : ℝ) < cheb 3 k := by exact_mod_cast h1
    simp [photonNorm] at h
    linarith
  · have hy : 1 < Real.sqrt ℓ := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hl)
    rw [photonNorm_eq_vendored ℓ _ hℓ, cheb3_eq_phi_add_inv_vendored] at h
    have hN : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [hN, pow_mul] at h
    have hx : 1 < (goldenRatio ^ 2) ^ (2 ^ k) := by
      apply one_lt_pow₀ _ (by positivity)
      nlinarith [one_lt_goldenRatio]
    have hy' : 1 < Real.sqrt ℓ ^ (2 ^ k) := one_lt_pow₀ hy (by positivity)
    have heq := inv_add_inj_vendored hy' hx h
    have hyx : Real.sqrt ℓ = goldenRatio ^ 2 := by
      have := (pow_left_inj₀ (by positivity) (by positivity) (by positivity)).mp heq
      exact this
    have hℓφ : (ℓ : ℝ) = 3 * goldenRatio + 2 := by
      have h1 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) ℓ)
      rw [hyx] at h1
      nlinarith [goldenRatio_sq, h1]
    have hirr : Irrational (((3 : ℚ) : ℝ) * goldenRatio + ((2 : ℚ) : ℝ)) :=
      (goldenRatio_irrational.ratCast_mul (by norm_num : (3 : ℚ) ≠ 0)).add_ratCast 2
    exact hirr ⟨(ℓ : ℚ), by push_cast; linarith [hℓφ]⟩

/-! ### BEDROCK §6 targets that are plain arithmetic -/

/-- `F₁₂ = 144 = 12²`; and `k² = F_k` fails at the kissing numbers `k = 2, 6, 24` of dimensions `1, 2, 4`
(the Ljunggren–Cohn uniqueness of `144` as a non-trivial Fibonacci square is NOT formalised). -/
theorem fib_twelve_vendored : Nat.fib 12 = 144 ∧ 144 = 12 ^ 2 ∧ Nat.fib 2 ≠ 2 ^ 2 ∧ Nat.fib 6 ≠ 6 ^ 2 ∧ Nat.fib 24 ≠ 24 ^ 2 := by
  refine ⟨by decide, by norm_num, by decide, by decide, by decide⟩

/-- Fibonacci squares among `n < 31`: only `n = 0, 1, 2, 12` (a finite check, not the Cohn theorem). -/
theorem fib_squares_upto_vendored : ∀ n < 31, IsSquare (Nat.fib n) ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 12 := by
  decide +kernel

/-- `α⁻¹` backbone integer: `144 − 7 = 137`; and `144 = 12²`. -/
theorem alpha_backbone_vendored : (144 : ℕ) - 7 = 137 := by norm_num

end Thermo47
