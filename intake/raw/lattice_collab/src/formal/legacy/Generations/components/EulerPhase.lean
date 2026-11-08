import Mathlib

/-!
# Early generations: the finite Euler half cannot reverse when the lens dominates

For a finite Euler half `E(t) = ∏_i (1 - r_i e^{-i ℓ_i t})⁻¹` (for primes, `r_p = p^{-1/2}`,
`ℓ_p = log p`) and any lens phase `θ`, the sieve phase is `Φ(t) = θ(t) + arg E(t)
= θ(t) - Σ_i arg (1 - r_i e^{-i ℓ_i t})`.

* `arg_factor`: each factor's argument is `arctan (r sin(ℓ t) / (1 - r cos(ℓ t)))`.
* `hasDerivAt_factorPhase`: its exact derivative.
* `factorPhase_deriv_le`: the sharp bound `≤ ℓ r / (1 - r)` (`= log p / (√p - 1)` for primes).
* `phase_strictMonoOn`: if `θ' > Σ ℓ_i r_i / (1 - r_i)` on an interval, `Φ` is strictly increasing
  there, so every level (in particular every tooth level `π/2 + kπ`) is crossed at most once:
  no births are possible (`phase_level_subsingleton`).
-/

open Real

namespace Generations

/-- Phase of one Euler factor: `arg (1 - r e^{-i ℓ t})`, written as an arctangent. -/
noncomputable def factorPhase (r ℓ t : ℝ) : ℝ := arctan (r * sin (ℓ * t) / (1 - r * cos (ℓ * t)))

lemma one_sub_mul_cos_pos {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : 0 < 1 - r * cos x := by
  have : r * cos x ≤ r := by nlinarith [cos_le_one x]
  linarith

lemma factor_denom_eq (r x : ℝ) :
    1 - 2 * r * cos x + r ^ 2 = (1 - r * cos x) ^ 2 + (r * sin x) ^ 2 := by
  have := sin_sq_add_cos_sq x
  linear_combination (-(r ^ 2)) * this

lemma factor_denom_pos {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : 0 < 1 - 2 * r * cos x + r ^ 2 := by
  rw [factor_denom_eq]
  have := one_sub_mul_cos_pos (x := x) hr0 hr1
  positivity

/-- For `Re z > 0`, `arg z = arctan (Im z / Re z)`. -/
lemma arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.arg z = arctan (z.im / z.re) := by
  have h := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  rw [← Complex.tan_arg, arctan_tan]
  · linarith [neg_abs_le (Complex.arg z)]
  · linarith [le_abs_self (Complex.arg z)]

/-- Each Euler factor's argument is the arctangent formula. -/
theorem arg_factor {r ℓ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    Complex.arg (1 - (r : ℂ) * Complex.exp (((-(ℓ * t) : ℝ) : ℂ) * Complex.I)) = factorPhase r ℓ t := by
  set w := Complex.exp (((-(ℓ * t) : ℝ) : ℂ) * Complex.I) with hw
  have hwre : w.re = cos (ℓ * t) := by rw [hw, Complex.exp_ofReal_mul_I_re, cos_neg]
  have hwim : w.im = -sin (ℓ * t) := by rw [hw, Complex.exp_ofReal_mul_I_im, sin_neg]
  have hre : (1 - (r : ℂ) * w).re = 1 - r * cos (ℓ * t) := by
    simp [Complex.sub_re, Complex.mul_re, hwre]
  have him : (1 - (r : ℂ) * w).im = r * sin (ℓ * t) := by
    simp [Complex.sub_im, Complex.mul_im, hwim]
  rw [arg_eq_arctan_of_re_pos (by rw [hre]; exact one_sub_mul_cos_pos hr0 hr1), hre, him]
  rfl

/-- Exact derivative of one factor's phase. -/
theorem hasDerivAt_factorPhase {r ℓ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    HasDerivAt (factorPhase r ℓ)
      (ℓ * (r * cos (ℓ * t) - r ^ 2) / (1 - 2 * r * cos (ℓ * t) + r ^ 2)) t := by
  have hl : HasDerivAt (fun t => ℓ * t) ℓ t := by simpa using (hasDerivAt_id t).const_mul ℓ
  have hnum : HasDerivAt (fun t => r * sin (ℓ * t)) (r * (cos (ℓ * t) * ℓ)) t := hl.sin.const_mul r
  have hden : HasDerivAt (fun t => 1 - r * cos (ℓ * t)) (-(r * (-sin (ℓ * t) * ℓ))) t :=
    (hl.cos.const_mul r).const_sub 1
  have hpos := one_sub_mul_cos_pos (x := ℓ * t) hr0 hr1
  have hq := (hnum.div hden hpos.ne').arctan
  simp only [Pi.div_apply] at hq
  convert hq using 1
  have hD := factor_denom_pos (x := ℓ * t) hr0 hr1
  have hsc := sin_sq_add_cos_sq (ℓ * t)
  have key : 1 + (r * sin (ℓ * t) / (1 - r * cos (ℓ * t))) ^ 2
      = (1 - 2 * r * cos (ℓ * t) + r ^ 2) / (1 - r * cos (ℓ * t)) ^ 2 := by
    rw [factor_denom_eq]; field_simp
  have hD' := hD.ne'
  have hp' := hpos.ne'
  rw [key]
  have e1 : ∀ N : ℝ, 1 / ((1 - 2 * r * cos (ℓ * t) + r ^ 2) / (1 - r * cos (ℓ * t)) ^ 2) *
      (N / (1 - r * cos (ℓ * t)) ^ 2) = N / (1 - 2 * r * cos (ℓ * t) + r ^ 2) := by
    intro N; field_simp
  rw [e1]
  congr 1
  linear_combination (ℓ * r ^ 2) * hsc

/-- The sharp bound on one factor's phase speed: `≤ ℓ r / (1 - r)`. -/
theorem factorPhase_deriv_le {r ℓ x : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hℓ : 0 ≤ ℓ) :
    ℓ * (r * cos x - r ^ 2) / (1 - 2 * r * cos x + r ^ 2) ≤ ℓ * r / (1 - r) := by
  have hD := factor_denom_pos (x := x) hr0 hr1
  have h1 : 0 < 1 - r := by linarith
  rw [div_le_div_iff₀ hD h1]
  have hc := cos_le_one x
  have : 0 ≤ ℓ * r := mul_nonneg hℓ hr0
  nlinarith [mul_nonneg this (sub_nonneg.mpr hc), mul_nonneg (mul_nonneg this (sub_nonneg.mpr hc)) hr0]

/-- The full sieve phase of a finite Euler half with lens `θ`. -/
noncomputable def sievePhase {ι : Type*} (s : Finset ι) (r ℓ : ι → ℝ) (θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  θ t - ∑ i ∈ s, factorPhase (r i) (ℓ i) t

theorem hasDerivAt_sievePhase {ι : Type*} (s : Finset ι) (r ℓ : ι → ℝ)
    (hr0 : ∀ i ∈ s, 0 ≤ r i) (hr1 : ∀ i ∈ s, r i < 1) {θ θ' : ℝ → ℝ}
    (hθ : ∀ t, HasDerivAt θ (θ' t) t) (t : ℝ) :
    HasDerivAt (sievePhase s r ℓ θ)
      (θ' t - ∑ i ∈ s, ℓ i * (r i * cos (ℓ i * t) - r i ^ 2) /
        (1 - 2 * r i * cos (ℓ i * t) + r i ^ 2)) t := by
  unfold sievePhase
  have hsum : HasDerivAt (fun t => ∑ i ∈ s, factorPhase (r i) (ℓ i) t)
      (∑ i ∈ s, ℓ i * (r i * cos (ℓ i * t) - r i ^ 2) /
        (1 - 2 * r i * cos (ℓ i * t) + r i ^ 2)) t :=
    HasDerivAt.fun_sum (fun i hi => hasDerivAt_factorPhase (hr0 i hi) (hr1 i hi) t)
  exact (hθ t).sub hsum

/-- **Early generations: no reversal.** If the lens speed exceeds `Σ ℓ_i r_i / (1 - r_i)` on the
interior of a convex set `I`, the sieve phase is strictly increasing on `I`. -/
theorem phase_strictMonoOn {ι : Type*} (s : Finset ι) (r ℓ : ι → ℝ)
    (hr0 : ∀ i ∈ s, 0 ≤ r i) (hr1 : ∀ i ∈ s, r i < 1) (hℓ : ∀ i ∈ s, 0 ≤ ℓ i)
    {θ θ' : ℝ → ℝ} (hθ : ∀ t, HasDerivAt θ (θ' t) t) {I : Set ℝ} (hI : Convex ℝ I)
    (hlens : ∀ t ∈ interior I, ∑ i ∈ s, ℓ i * r i / (1 - r i) < θ' t) :
    StrictMonoOn (sievePhase s r ℓ θ) I := by
  apply strictMonoOn_of_deriv_pos hI
  · exact fun t _ => (hasDerivAt_sievePhase s r ℓ hr0 hr1 hθ t).continuousAt.continuousWithinAt
  · intro t ht
    rw [(hasDerivAt_sievePhase s r ℓ hr0 hr1 hθ t).deriv]
    have hb : ∑ i ∈ s, ℓ i * (r i * cos (ℓ i * t) - r i ^ 2) /
        (1 - 2 * r i * cos (ℓ i * t) + r i ^ 2) ≤ ∑ i ∈ s, ℓ i * r i / (1 - r i) :=
      Finset.sum_le_sum fun i hi => factorPhase_deriv_le (hr0 i hi) (hr1 i hi) (hℓ i hi)
    linarith [hlens t ht]

/-- **No births.** Under lens dominance every level (in particular every tooth level
`π/2 + k π`) is reached at most once in `I`. -/
theorem phase_level_subsingleton {ι : Type*} (s : Finset ι) (r ℓ : ι → ℝ)
    (hr0 : ∀ i ∈ s, 0 ≤ r i) (hr1 : ∀ i ∈ s, r i < 1) (hℓ : ∀ i ∈ s, 0 ≤ ℓ i)
    {θ θ' : ℝ → ℝ} (hθ : ∀ t, HasDerivAt θ (θ' t) t) {I : Set ℝ} (hI : Convex ℝ I)
    (hlens : ∀ t ∈ interior I, ∑ i ∈ s, ℓ i * r i / (1 - r i) < θ' t) (c : ℝ) :
    {t ∈ I | sievePhase s r ℓ θ t = c}.Subsingleton := by
  intro a ha b hb
  exact (phase_strictMonoOn s r ℓ hr0 hr1 hℓ hθ hI hlens).injOn ha.1 hb.1 (ha.2.trans hb.2.symm)

/-- For primes: `ℓ r / (1 - r)` with `r = p^{-1/2}`, `ℓ = log p` equals `log p / (√p - 1)`. -/
lemma prime_rate {p : ℝ} (hp : 1 < p) :
    log p * (√p)⁻¹ / (1 - (√p)⁻¹) = log p / (√p - 1) := by
  have hs : 1 < √p := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hp
  have h0 : (0 : ℝ) < √p := by linarith
  field_simp

end Generations
