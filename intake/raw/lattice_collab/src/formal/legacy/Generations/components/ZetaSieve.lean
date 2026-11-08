import Mathlib

/-!
# Early generations for ζ's own Euler sieve

Everything here is about Mathlib's `riemannZeta`, its `Gammaℝ`, and the actual primes.

* `hardyZ_real`: with ζ's lens `θ = rsTheta`, `Z(t) = e^{iθ(t)} ζ(1/2+it)` is real.
* `eulerHalf_phase`: `e^{iθ(t)} E_X(1/2+it) = |E_X(1/2+it)| e^{iΦ_X(t)}`, where
  `E_X(s) = ∏_{p ≤ X} (1 - p^{-s})⁻¹` and `Φ_X = θ - Σ_{p ≤ X} arg (1 - p^{-1/2-it})`.
* `truncatedZ_re_eq_zero_iff`: the truncated Hardy function `Re (e^{iθ} E_X)` vanishes exactly on
  the tooth levels `Φ_X = (2k+1)π/2`.
* `zetaSieve_strictMonoOn`: if `Σ_{p ≤ X} log p/(√p - 1) < ½ log (t₀/2π) - 1/t₀²`, then `Φ_X` is
  strictly increasing on `[t₀, ∞)`; `zetaSieve_no_births`: every tooth level is met at most once.
* `zeta_early_generations`: the same with the explicit prime budget `2(2+√2) log 4 · √X`.
-/

open Real Filter Topology ComplexConjugate

namespace Generations

/-- The phase carried by the Euler primes `p ≤ X` on the critical line. -/
noncomputable def primePhase (X : ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, factorPhase (√(p : ℝ))⁻¹ (Real.log p) t

/-- ζ's sieve phase at depth `X`: the lens minus the Euler primes up to `X`. -/
noncomputable def zetaSievePhase (X : ℕ) (t : ℝ) : ℝ := rsTheta t - primePhase X t

/-- The truncated Euler product `∏_{p ≤ X} (1 - p^{-s})⁻¹`. -/
noncomputable def eulerHalf (X : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ (Finset.range (X + 1)).filter Nat.Prime, (1 - (p : ℂ) ^ (-s))⁻¹

/-- **ζ's lens is the right one:** `e^{iθ(t)} ζ(1/2+it)` is real. -/
theorem hardyZ_real (t : ℝ) :
    (Complex.exp (rsTheta t * Complex.I) * riemannZeta (1 / 2 + t * Complex.I)).im = 0 := by
  have hre : 0 < (1 / 2 + t * Complex.I).re := by simp
  rw [rsTheta_phase, div_mul_eq_mul_div, ← completed_eq_Gammaℝ_mul hre, Complex.div_ofReal_im,
    completedRiemannZeta_critical_real, zero_div]

section primes

variable {p : ℕ} (hp : p.Prime)
include hp

lemma prime_one_lt : (1 : ℝ) < p := by exact_mod_cast hp.one_lt

omit hp in
lemma prime_r_nonneg : 0 ≤ (√(p : ℝ))⁻¹ := by positivity

lemma prime_r_lt_one : (√(p : ℝ))⁻¹ < 1 := by
  have h : 1 < √(p : ℝ) := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (prime_one_lt hp)
  exact inv_lt_one_of_one_lt₀ h

lemma prime_log_nonneg : 0 ≤ Real.log p := Real.log_nonneg (prime_one_lt hp).le

/-- `p^{-(1/2+it)} = p^{-1/2} e^{-i t log p}`. -/
lemma prime_cpow_critical (t : ℝ) :
    (p : ℂ) ^ (-(1 / 2 + t * Complex.I)) =
      (((√(p : ℝ))⁻¹ : ℝ) : ℂ) * Complex.exp (((-(Real.log p * t)) : ℝ) * Complex.I) := by
  have hp0 : (0 : ℝ) < p := by linarith [prime_one_lt hp]
  have hsqrt : (√(p : ℝ))⁻¹ = Real.exp (-(1 / 2) * Real.log p) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp0, ← Real.exp_neg]
    congr 1; ring
  rw [hsqrt, Complex.ofReal_exp, ← Complex.exp_add,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hp0.ne'),
    show (p : ℂ) = ((p : ℝ) : ℂ) by simp, ← Complex.ofReal_log hp0.le]
  congr 1; push_cast; ring

/-- Polar form of one Euler factor on the critical line. -/
lemma euler_factor_polar (t : ℝ) :
    1 - (p : ℂ) ^ (-(1 / 2 + t * Complex.I)) =
      ((‖1 - (p : ℂ) ^ (-(1 / 2 + t * Complex.I))‖ : ℝ) : ℂ) *
        Complex.exp ((factorPhase (√(p : ℝ))⁻¹ (Real.log p) t : ℝ) * Complex.I) := by
  rw [← arg_factor (prime_r_nonneg (p := p)) (prime_r_lt_one hp) t, ← prime_cpow_critical hp t,
    Complex.norm_mul_exp_arg_mul_I]

lemma euler_factor_ne_zero (t : ℝ) : 1 - (p : ℂ) ^ (-(1 / 2 + t * Complex.I)) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  rw [prime_cpow_critical hp t] at hre
  have hc : (Complex.exp (((-(Real.log p * t)) : ℝ) * Complex.I)).re = Real.cos (-(Real.log p * t)) :=
    Complex.exp_ofReal_mul_I_re _
  simp only [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, hc, Complex.zero_re] at hre
  have := one_sub_mul_cos_pos (x := -(Real.log p * t)) (prime_r_nonneg (p := p)) (prime_r_lt_one hp)
  linarith

end primes

/-- **The sieve phase is the phase of the lens times the truncated Euler product.** -/
theorem eulerHalf_phase (X : ℕ) (t : ℝ) :
    Complex.exp (zetaSievePhase X t * Complex.I) * (‖eulerHalf X (1 / 2 + t * Complex.I)‖ : ℂ) =
      Complex.exp (rsTheta t * Complex.I) * eulerHalf X (1 / 2 + t * Complex.I) := by
  set S := (Finset.range (X + 1)).filter Nat.Prime with hS
  set Q : ℝ := ∏ p ∈ S, ‖1 - (p : ℂ) ^ (-(1 / 2 + t * Complex.I))‖⁻¹ with hQ
  have hQpos : 0 < Q := by
    rw [hQ]
    apply Finset.prod_pos
    intro p hp
    exact inv_pos.mpr (norm_pos_iff.mpr (euler_factor_ne_zero (Finset.mem_filter.mp hp).2 t))
  have hE : eulerHalf X (1 / 2 + t * Complex.I) =
      (Q : ℂ) * Complex.exp (-(primePhase X t : ℂ) * Complex.I) := by
    unfold eulerHalf primePhase
    rw [← hS, Finset.prod_congr rfl (fun p hp =>
      congrArg (·⁻¹) (euler_factor_polar (Finset.mem_filter.mp hp).2 t))]
    simp only [mul_inv, ← Complex.exp_neg]
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, hQ]
    push_cast
    congr 1
    congr 1
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  have hnorm : ‖eulerHalf X (1 / 2 + t * Complex.I)‖ = Q := by
    rw [hE, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQpos,
      show -(primePhase X t : ℂ) * Complex.I = ((-primePhase X t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hnorm, hE, zetaSievePhase]
  rw [show ((rsTheta t - primePhase X t : ℝ) : ℂ) * Complex.I =
      (rsTheta t : ℂ) * Complex.I + (-(primePhase X t : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add]
  ring

/-- The truncated Hardy function `Re (e^{iθ} E_X)` vanishes exactly on the tooth levels. -/
theorem truncatedZ_re_eq_zero_iff (X : ℕ) (t : ℝ) :
    (Complex.exp (rsTheta t * Complex.I) * eulerHalf X (1 / 2 + t * Complex.I)).re = 0 ↔
      ∃ k : ℤ, zetaSievePhase X t = (2 * k + 1) * π / 2 := by
  rw [← eulerHalf_phase, ← Real.cos_eq_zero_iff]
  have hE : eulerHalf X (1 / 2 + t * Complex.I) ≠ 0 := by
    unfold eulerHalf
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact inv_ne_zero (euler_factor_ne_zero (Finset.mem_filter.mp hp).2 t)
  have hpos : 0 < ‖eulerHalf X (1 / 2 + t * Complex.I)‖ := norm_pos_iff.mpr hE
  rw [Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · exact h
    · exact absurd h hpos.ne'
  · intro h; rw [h, zero_mul]

/-- The prime phase moves no faster than the prime budget `Σ_{p ≤ X} log p/(√p - 1)`. -/
lemma primePhase_sub_le (X : ℕ) {a b : ℝ} (hab : a ≤ b) :
    primePhase X b - primePhase X a ≤ primeRateSum X * (b - a) := by
  set S := (Finset.range (X + 1)).filter Nat.Prime with hS
  have hd : ∀ x, HasDerivAt (primePhase X)
      (∑ p ∈ S, Real.log p * ((√(p : ℝ))⁻¹ * Real.cos (Real.log p * x) - (√(p : ℝ))⁻¹ ^ 2) /
        (1 - 2 * (√(p : ℝ))⁻¹ * Real.cos (Real.log p * x) + (√(p : ℝ))⁻¹ ^ 2)) x := by
    intro x
    unfold primePhase
    exact HasDerivAt.fun_sum (fun p hp => hasDerivAt_factorPhase
      (prime_r_nonneg (p := p)) (prime_r_lt_one (Finset.mem_filter.mp hp).2) x)
  refine image_sub_le_mul_sub_of_deriv_le (fun x => (hd x).differentiableAt) (fun x => ?_) hab
  rw [(hd x).deriv, primeRateSum]
  refine Finset.sum_le_sum (fun p hp => ?_)
  have hpp := (Finset.mem_filter.mp hp).2
  rw [← prime_rate (prime_one_lt hpp)]
  exact factorPhase_deriv_le (prime_r_nonneg (p := p)) (prime_r_lt_one hpp) (prime_log_nonneg hpp)

/-- **Early generations for ζ.** If the prime budget is below the lens speed at `t₀`, ζ's sieve
phase at depth `X` is strictly increasing on `[t₀, ∞)`. -/
theorem zetaSieve_strictMonoOn (X : ℕ) {t₀ : ℝ} (ht₀ : 1 ≤ t₀)
    (hdom : primeRateSum X < 1 / 2 * Real.log (t₀ / (2 * π)) - 1 / t₀ ^ 2) :
    StrictMonoOn (zetaSievePhase X) (Set.Ici t₀) := by
  intro a ha b hb hab
  have ha1 : 1 ≤ a := le_trans ht₀ ha
  have hθ := rsTheta_rate ha1 hab.le
  have hP := primePhase_sub_le X hab.le
  have hmono : 1 / 2 * Real.log (t₀ / (2 * π)) - 1 / t₀ ^ 2 ≤
      1 / 2 * Real.log (a / (2 * π)) - 1 / a ^ 2 := by
    have h1 : Real.log (t₀ / (2 * π)) ≤ Real.log (a / (2 * π)) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ha (by positivity))
    have h2 : 1 / a ^ 2 ≤ 1 / t₀ ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith) ha 2)
    linarith
  have hgap : 0 < (1 / 2 * Real.log (a / (2 * π)) - 1 / a ^ 2 - primeRateSum X) * (b - a) :=
    mul_pos (by linarith) (by linarith)
  have e : (1 / 2 * Real.log (a / (2 * π)) - 1 / a ^ 2 - primeRateSum X) * (b - a) =
      (1 / 2 * Real.log (a / (2 * π)) - 1 / a ^ 2) * (b - a) - primeRateSum X * (b - a) := by ring
  unfold zetaSievePhase
  linarith

/-- **No births for ζ's early generations:** each tooth level `(2k+1)π/2` (equivalently, each
zero of the truncated Hardy function) is met at most once on `[t₀, ∞)`. -/
theorem zetaSieve_no_births (X : ℕ) {t₀ : ℝ} (ht₀ : 1 ≤ t₀)
    (hdom : primeRateSum X < 1 / 2 * Real.log (t₀ / (2 * π)) - 1 / t₀ ^ 2) (k : ℤ) :
    {t ∈ Set.Ici t₀ | zetaSievePhase X t = (2 * k + 1) * π / 2}.Subsingleton := by
  intro a ha b hb
  exact (zetaSieve_strictMonoOn X ht₀ hdom).injOn ha.1 hb.1 (ha.2.trans hb.2.symm)

/-- **ζ's early generations, explicit form.** If `2(2+√2) log 4 · √X < ½ log (t₀/2π) - 1/t₀²`, then
ζ's sieve phase at depth `X` is strictly increasing on `[t₀, ∞)`, so the truncated Hardy function
`Re (e^{iθ} E_X)` has at most one zero at each tooth level there. -/
theorem zeta_early_generations (X : ℕ) {t₀ : ℝ} (ht₀ : 1 ≤ t₀)
    (hdom : 2 * (2 + √2) * Real.log 4 * √(X : ℝ) < 1 / 2 * Real.log (t₀ / (2 * π)) - 1 / t₀ ^ 2) :
    StrictMonoOn (zetaSievePhase X) (Set.Ici t₀) ∧
      ∀ k : ℤ, {t ∈ Set.Ici t₀ |
        (Complex.exp (rsTheta t * Complex.I) * eulerHalf X (1 / 2 + t * Complex.I)).re = 0 ∧
          zetaSievePhase X t = (2 * k + 1) * π / 2}.Subsingleton := by
  have hdom' := lt_of_le_of_lt (primeRateSum_le X) hdom
  refine ⟨zetaSieve_strictMonoOn X ht₀ hdom', fun k => ?_⟩
  intro a ha b hb
  exact zetaSieve_no_births X ht₀ hdom' k ⟨ha.1, ha.2.2⟩ ⟨hb.1, hb.2.2⟩

end Generations
