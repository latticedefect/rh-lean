import Mathlib

/-!
# The phase–charge identity in Lean: the strip kernel, its Fourier law, and the Clausen form (2026-10-28 (15))

The clock on the critical line is a weighted average of a "charge" on the pole line `Re s = 1`. The weight is the
strip kernel `K(x) = (π/2) sech²(πx)` (`stripKernel`, `stripKernel_eq_sech`). This file proves the law the whole
identity rests on, then the per-prime phase–charge law.

* `stripKernel` is the derivative of the logistic map `σ(x) = 1/(1 + e^{-2πx})` (`hasDerivAt_logisticPi`), a
  bijection `ℝ → (0,1)` (`logisticPi_image`). So `K` is a probability density (`integral_stripKernel`), and
  `σ^a (1-σ)^{-a} = e^{2πax}` (`logistic_cpow`).
* **`stripKernel_fourier`**: `∫ K(x) e^{iωx} dx = (ω/2)/sinh(ω/2)` for `ω ≠ 0`. Via `v = σ(x)` it is Euler's Beta
  integral `B(1+a, 1-a) = Γ(1+a)Γ(1-a) = πa/sin(πa)` at `a = iω/2π` (Mathlib: `Gamma_mul_Gamma_eq_betaIntegral`,
  `Gamma_mul_Gamma_one_sub`). No contour integration is needed.
* **`stripKernel_transfer`**, `stripKernel_transfer_sin`: a tone `e^{iωu}` on the pole line reaches the critical line
  as `m(ω) e^{iωt}`, `m(ω) = (ω/2)/sinh(ω/2)` (`stripMult`).
* Uses `hasSum_factorPhase` (SwingBook): one Euler factor's phase is `Σ_n r^n sin(nℓt)/n`.
* **`factorPhase_eq_strip_clausen`**: with `r = e^{-ℓ/2}`, the factor's phase is the strip average of its Clausen
  charge, `factorPhase r ℓ t = ∫ K(t-u) A_ℓ(u) du`, where `A_ℓ(u) = Σ_n (1 - e^{-nℓ}) sin(nℓu)/(n²ℓ)`.
  The charge's coefficients `(1 - e^{-nℓ})/(n²ℓ)` times `m(nℓ)` give exactly `e^{-nℓ/2}/n`.
* **`primePhase_eq_strip_clausen`**: the same for the whole Euler sieve up to `X`, with `ℓ = log p`, `r = p^{-1/2}`.
-/

open MeasureTheory Set

namespace Generations


/-- The logistic map `σ(x) = 1/(1 + e^{-2πx})`, a bijection `ℝ → (0, 1)`. -/
noncomputable def logisticPi (x : ℝ) : ℝ := 1 / (1 + Real.exp (-(2 * Real.pi * x)))

/-- The strip kernel `K(x) = 2π e^{-2πx}/(1 + e^{-2πx})²`, the derivative of `logisticPi`; it equals
`(π/2) sech²(πx)` (`stripKernel_eq_sech`). -/
noncomputable def stripKernel (x : ℝ) : ℝ :=
  2 * Real.pi * Real.exp (-(2 * Real.pi * x)) / (1 + Real.exp (-(2 * Real.pi * x))) ^ 2

lemma stripKernel_pos (x : ℝ) : 0 < stripKernel x := by
  unfold stripKernel; have := Real.pi_pos; positivity

lemma stripKernel_eq_sech (x : ℝ) : stripKernel x = Real.pi / 2 / Real.cosh (Real.pi * x) ^ 2 := by
  unfold stripKernel
  rw [Real.cosh_eq]
  have h1 : Real.exp (-(2 * Real.pi * x)) = Real.exp (-(Real.pi * x)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : Real.exp (Real.pi * x) * Real.exp (-(Real.pi * x)) = 1 := by
    rw [← Real.exp_add]; simp
  have hE : 0 < Real.exp (-(Real.pi * x)) := Real.exp_pos _
  have hF : 0 < Real.exp (Real.pi * x) := Real.exp_pos _
  rw [h1]
  field_simp
  have : Real.exp (Real.pi * x) = (Real.exp (-(Real.pi * x)))⁻¹ := by
    rw [← Real.exp_neg, neg_neg]
  rw [this]
  field_simp

lemma logisticPi_pos (x : ℝ) : 0 < logisticPi x := by unfold logisticPi; positivity

lemma logisticPi_lt_one (x : ℝ) : logisticPi x < 1 := by
  unfold logisticPi
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (-(2 * Real.pi * x))]

lemma hasDerivAt_logisticPi (x : ℝ) : HasDerivAt logisticPi (stripKernel x) x := by
  have hl : HasDerivAt (fun x : ℝ => -(2 * Real.pi * x)) (-(2 * Real.pi)) x := by
    simpa using ((hasDerivAt_id x).const_mul (2 * Real.pi)).neg
  have he := hl.exp
  have hd : HasDerivAt (fun x => 1 + Real.exp (-(2 * Real.pi * x)))
      (Real.exp (-(2 * Real.pi * x)) * -(2 * Real.pi)) x := he.const_add 1
  have hpos : 1 + Real.exp (-(2 * Real.pi * x)) ≠ 0 := by positivity
  have := (hasDerivAt_const x (1 : ℝ)).div hd hpos
  unfold logisticPi stripKernel
  convert this using 1
  ring

lemma logisticPi_strictMono : StrictMono logisticPi := by
  intro a b hab
  unfold logisticPi
  apply one_div_lt_one_div_of_lt (by positivity)
  have : Real.exp (-(2 * Real.pi * b)) < Real.exp (-(2 * Real.pi * a)) := by
    apply Real.exp_lt_exp.mpr; nlinarith [Real.pi_pos]
  linarith

lemma logisticPi_image : logisticPi '' univ = Ioo 0 1 := by
  ext v
  simp only [mem_image, mem_univ, true_and, mem_Ioo]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨logisticPi_pos x, logisticPi_lt_one x⟩
  · rintro ⟨h0, h1⟩
    refine ⟨Real.log (v / (1 - v)) / (2 * Real.pi), ?_⟩
    unfold logisticPi
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    rw [show -(2 * Real.pi * (Real.log (v / (1 - v)) / (2 * Real.pi))) = Real.log ((1 - v) / v) by
      rw [mul_div_cancel₀ _ hpi, ← Real.log_inv, inv_div]]
    rw [Real.exp_log (by apply div_pos <;> linarith)]
    field_simp
    ring

/-- `σ(x)^a (1 - σ(x))^{-a} = e^{2πax}` for complex `a`. -/
lemma logistic_cpow (x : ℝ) (a : ℂ) :
    ((logisticPi x : ℝ) : ℂ) ^ a * (1 - ((logisticPi x : ℝ) : ℂ)) ^ (-a) =
      Complex.exp (2 * Real.pi * x * a) := by
  have hs0 := logisticPi_pos x
  have hs1 := logisticPi_lt_one x
  have hc : (1 - ((logisticPi x : ℝ) : ℂ)) = ((1 - logisticPi x : ℝ) : ℂ) := by push_cast; ring
  rw [hc, Complex.cpow_def_of_ne_zero (by exact_mod_cast hs0.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast (sub_pos.mpr hs1).ne'), ← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_log hs0.le, ← Complex.ofReal_log (sub_pos.mpr hs1).le]
  have key : Real.log (logisticPi x) - Real.log (1 - logisticPi x) = 2 * Real.pi * x := by
    rw [← Real.log_div hs0.ne' (sub_pos.mpr hs1).ne']
    have : logisticPi x / (1 - logisticPi x) = Real.exp (2 * Real.pi * x) := by
      unfold logisticPi
      have hE : 0 < Real.exp (-(2 * Real.pi * x)) := Real.exp_pos _
      have hinv : Real.exp (2 * Real.pi * x) = (Real.exp (-(2 * Real.pi * x)))⁻¹ := by
        rw [← Real.exp_neg, neg_neg]
      rw [hinv]; field_simp; ring
    rw [this, Real.log_exp]
  have : (Real.log (logisticPi x) : ℂ) * a + (Real.log (1 - logisticPi x) : ℂ) * -a =
      ((Real.log (logisticPi x) - Real.log (1 - logisticPi x) : ℝ) : ℂ) * a := by push_cast; ring
  rw [this, key]; push_cast; ring

lemma continuous_stripKernel : Continuous stripKernel := by
  unfold stripKernel
  exact Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)

/-- The change of variables `v = σ(x)`: `∫_ℝ K(x) g(σ x) dx = ∫_{(0,1)} g`. -/
lemma integral_stripKernel_comp (g : ℝ → ℂ) :
    ∫ x : ℝ, (stripKernel x : ℂ) * g (logisticPi x) = ∫ v in Ioo 0 1, g v := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := logisticPi)
    (f' := stripKernel) MeasurableSet.univ (fun x _ => (hasDerivAt_logisticPi x).hasDerivWithinAt)
    logisticPi_strictMono.injective.injOn g
  rw [logisticPi_image, setIntegral_univ] at h
  rw [h]
  congr 1; funext x
  rw [abs_of_pos (stripKernel_pos x), Complex.real_smul]

lemma integrable_stripKernel : Integrable stripKernel := by
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul (s := univ) (f := logisticPi)
    (f' := stripKernel) MeasurableSet.univ (fun x _ => (hasDerivAt_logisticPi x).hasDerivWithinAt)
    logisticPi_strictMono.injective.injOn (fun _ => (1 : ℝ))).mp
  rw [logisticPi_image] at h
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 1) := by
    exact integrableOn_const (by simp) 
  have := h h1
  rw [integrableOn_univ] at this
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp [abs_of_pos (stripKernel_pos x)]

/-- The kernel is a probability density: `∫ K = 1`. -/
lemma integral_stripKernel : ∫ x : ℝ, stripKernel x = 1 := by
  have h := integral_stripKernel_comp (fun _ => (1 : ℂ))
  simp only [mul_one, integral_const] at h
  have h' : ((∫ x : ℝ, stripKernel x : ℝ) : ℂ) = 1 := by
    rw [← integral_complex_ofReal, h]; simp
  exact_mod_cast h'

/-- **The strip kernel's Fourier law.** `∫ (π/2) sech²(πx) e^{iωx} dx = (ω/2)/sinh(ω/2)` for `ω ≠ 0`.
Via `v = σ(x)` it is Euler's Beta integral `B(1+a, 1-a) = Γ(1+a)Γ(1-a) = πa/sin(πa)` at `a = iω/2π`. -/
theorem stripKernel_fourier {ω : ℝ} (hω : ω ≠ 0) :
    ∫ x : ℝ, (stripKernel x : ℂ) * Complex.exp (ω * x * Complex.I) =
      ((ω / 2 / Real.sinh (ω / 2) : ℝ) : ℂ) := by
  set a : ℂ := ω * Complex.I / (2 * Real.pi) with ha
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ha0 : a ≠ 0 := by
    rw [ha]; apply div_ne_zero (mul_ne_zero (by exact_mod_cast hω) Complex.I_ne_zero)
    exact mul_ne_zero two_ne_zero hpi
  have h1 : ∫ x : ℝ, (stripKernel x : ℂ) * Complex.exp (ω * x * Complex.I) =
      ∫ v : ℝ in Ioo 0 1, (v : ℂ) ^ a * (1 - (v : ℂ)) ^ (-a) := by
    rw [← integral_stripKernel_comp]
    congr 1; funext x
    rw [logistic_cpow, ha]
    congr 2
    field_simp
  have h2 : (∫ v : ℝ in Ioo 0 1, (v : ℂ) ^ a * (1 - (v : ℂ)) ^ (-a)) =
      Complex.betaIntegral (1 + a) (1 - a) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    congr 1; funext v
    congr 2 <;> ring
  have h3 := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := 1 + a) (t := 1 - a)
    (by rw [ha]; simp [Complex.div_re]) (by rw [ha]; simp [Complex.div_re])
  have hG2 : Complex.Gamma 2 = 1 := by
    rw [show (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]; simp
  rw [show (1 + a) + (1 - a) = 2 by ring, hG2, one_mul] at h3
  rw [h1, h2, ← h3, add_comm, Complex.Gamma_add_one a ha0, mul_assoc,
    Complex.Gamma_mul_Gamma_one_sub]
  have hs : Complex.sin (Real.pi * a) = (Real.sinh (ω / 2) : ℂ) * Complex.I := by
    rw [show (Real.pi : ℂ) * a = ((ω / 2 : ℝ) : ℂ) * Complex.I by rw [ha]; push_cast; field_simp,
      Complex.sin_mul_I, ← Complex.ofReal_sinh]
  have hsh : Real.sinh (ω / 2) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]; intro h; apply hω; linarith
  rw [hs, ha]
  push_cast
  field_simp

/-- The strip multiplier `m(ω) = (ω/2)/sinh(ω/2)`: how much a frequency `ω` on the pole line survives on the
critical line. -/
noncomputable def stripMult (ω : ℝ) : ℝ := ω / 2 / Real.sinh (ω / 2)

lemma stripMult_neg (ω : ℝ) : stripMult (-ω) = stripMult ω := by
  unfold stripMult; rw [show -ω / 2 = -(ω / 2) by ring, Real.sinh_neg, neg_div_neg_eq]

lemma integrable_stripKernel_exp (ω t : ℝ) :
    Integrable (fun u : ℝ => (stripKernel (t - u) : ℂ) * Complex.exp (ω * u * Complex.I)) := by
  have hK : Integrable (fun u : ℝ => stripKernel (t - u)) := integrable_stripKernel.comp_sub_left t
  refine Integrable.mono' hK ?_ (Filter.Eventually.of_forall fun u => ?_)
  · have hc := continuous_stripKernel
    exact (Continuous.aestronglyMeasurable (by fun_prop))
  · rw [norm_mul, show (ω : ℂ) * u * Complex.I = ((ω * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (stripKernel_pos _).le]

/-- **The strip transfer law.** A pure tone `e^{iωu}` on the pole line, averaged with the strip kernel, reaches
the critical line as `m(ω) e^{iωt}`. -/
theorem stripKernel_transfer {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    ∫ u : ℝ, (stripKernel (t - u) : ℂ) * Complex.exp (ω * u * Complex.I) =
      (stripMult ω : ℂ) * Complex.exp (ω * t * Complex.I) := by
  have hF := stripKernel_fourier (neg_ne_zero.mpr hω)
  have e : ∀ u : ℝ, (stripKernel (t - u) : ℂ) * Complex.exp (ω * u * Complex.I) =
      Complex.exp (ω * t * Complex.I) *
        ((stripKernel (t - u) : ℂ) * Complex.exp (((-ω : ℝ) : ℂ) * ((t - u : ℝ) : ℂ) * Complex.I)) := by
    intro u
    rw [show (ω : ℂ) * u * Complex.I = ω * t * Complex.I + ((-ω : ℝ) : ℂ) * ((t - u : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_add]
    ring
  simp_rw [e]
  rw [integral_const_mul,
    integral_sub_left_eq_self (fun x : ℝ => (stripKernel x : ℂ) * Complex.exp (((-ω : ℝ) : ℂ) * x * Complex.I))
      volume t, hF]
  rw [show -ω / 2 / Real.sinh (-ω / 2) = stripMult ω by rw [← stripMult_neg]; rfl]
  ring

/-- The sine form of the transfer law. -/
theorem stripKernel_transfer_sin {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    ∫ u : ℝ, stripKernel (t - u) * Real.sin (ω * u) = stripMult ω * Real.sin (ω * t) := by
  have h := congrArg Complex.im (stripKernel_transfer hω t)
  rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ (integrable_stripKernel_exp ω t)] at h
  simp only [Complex.imCLM_apply] at h
  have e1 : ∀ u : ℝ, ((stripKernel (t - u) : ℂ) * Complex.exp (ω * u * Complex.I)).im =
      stripKernel (t - u) * Real.sin (ω * u) := by
    intro u
    rw [show (ω : ℂ) * u * Complex.I = ((ω * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have e2 : ((stripMult ω : ℂ) * Complex.exp (ω * t * Complex.I)).im = stripMult ω * Real.sin (ω * t) := by
    rw [show (ω : ℂ) * t * Complex.I = ((ω * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  simp_rw [e1] at h
  rw [h, e2]

/-- One Euler factor's integrated pole-line charge (its Clausen charge), for `r = e^{-ℓ/2}`:
`A_ℓ(u) = Σ_n (1 - e^{-nℓ}) sin(nℓu)/(n²ℓ)`. In classical notation this is `[Cl₂(ℓu) - Im Li₂(e^{-ℓ} e^{iℓu})]/ℓ`
(Clausen function and dilogarithm); the series is absolutely convergent. -/
noncomputable def clausenCharge (ℓ u : ℝ) : ℝ :=
  ∑' n : ℕ, (1 - Real.exp (-(n * ℓ))) / (n ^ 2 * ℓ) * Real.sin (n * ℓ * u)

/-- **The Clausen form of one Euler factor's phase** (the phase–charge law for one prime). With `r = e^{-ℓ/2}`
(for a prime `r = p^{-1/2}`, `ℓ = log p`), the factor's phase on the critical line is the strip average of its
integrated pole-line charge: `factorPhase r ℓ t = ∫ K(t - u) A_ℓ(u) du`. -/
theorem factorPhase_eq_strip_clausen {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) :
    factorPhase (Real.exp (-(ℓ / 2))) ℓ t = ∫ u : ℝ, stripKernel (t - u) * clausenCharge ℓ u := by
  have hlt : ∀ x : ℝ, x < 0 → Real.exp x < 1 := fun x hx => by simpa using Real.exp_lt_exp.mpr hx
  set c : ℕ → ℝ := fun n => (1 - Real.exp (-(n * ℓ))) / (n ^ 2 * ℓ) with hc
  have hcb : ∀ n : ℕ, |c n| ≤ 1 / (n : ℝ) ^ 2 * ℓ⁻¹ := by
    intro n
    have h1 : 0 ≤ 1 - Real.exp (-(n * ℓ)) := by
      rw [sub_nonneg]; apply Real.exp_le_one_iff.mpr; have : (0 : ℝ) ≤ n * ℓ := by positivity
      linarith
    have h2 : 1 - Real.exp (-(n * ℓ)) ≤ 1 := by linarith [Real.exp_pos (-(n * ℓ))]
    simp only [hc]
    rw [abs_of_nonneg (by positivity)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [div_le_iff₀ (by positivity)]
      have : 1 / (n : ℝ) ^ 2 * ℓ⁻¹ * ((n : ℝ) ^ 2 * ℓ) = 1 := by field_simp
      linarith
  have hbs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2 * ℓ⁻¹) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_right _
  set F : ℕ → ℝ → ℝ := fun n u => stripKernel (t - u) * (c n * Real.sin (n * ℓ * u)) with hF
  have hK : Integrable (fun u : ℝ => stripKernel (t - u)) := integrable_stripKernel.comp_sub_left t
  have hKint : ∫ u : ℝ, stripKernel (t - u) = 1 := by
    rw [integral_sub_left_eq_self (fun x => stripKernel x) volume t, integral_stripKernel]
  have hFb : ∀ n u, ‖F n u‖ ≤ |c n| * stripKernel (t - u) := by
    intro n u
    simp only [hF, norm_mul, Real.norm_eq_abs, abs_of_pos (stripKernel_pos _)]
    have hs := Real.abs_sin_le_one (n * ℓ * u)
    have hk := (stripKernel_pos (t - u)).le
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (abs_nonneg (c n))) hk
    linarith
  have hFint : ∀ n, Integrable (F n) := by
    intro n
    refine Integrable.mono' (hK.const_mul |c n|) ?_ (Filter.Eventually.of_forall (hFb n))
    have hcK := continuous_stripKernel
    exact Continuous.aestronglyMeasurable (by simp only [hF]; fun_prop)
  have hFn : ∀ n, ∫ u, ‖F n u‖ ≤ |c n| := by
    intro n
    calc ∫ u, ‖F n u‖ ≤ ∫ u, |c n| * stripKernel (t - u) :=
          integral_mono (hFint n).norm (hK.const_mul _) (hFb n)
      _ = |c n| := by rw [integral_const_mul, hKint, mul_one]
  have hsum : Summable (fun n => ∫ u, ‖F n u‖) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun u => norm_nonneg _)
      (fun n => (hFn n).trans (hcb n)) hbs
  have hswap := integral_tsum_of_summable_integral_norm hFint hsum
  have hpoint : (fun u => ∑' n, F n u) = fun u => stripKernel (t - u) * clausenCharge ℓ u := by
    funext u; simp only [hF, clausenCharge, hc]; rw [tsum_mul_left]
  have hterm : ∀ n : ℕ, ∫ u, F n u = Real.exp (-(ℓ / 2)) ^ n * Real.sin (n * (ℓ * t)) / n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hF, hc]
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hω : (n : ℝ) * ℓ ≠ 0 := by positivity
      have htr := stripKernel_transfer_sin hω t
      have h1 : ∫ u, F n u = c n * ∫ u, stripKernel (t - u) * Real.sin (n * ℓ * u) := by
        rw [← integral_const_mul]; congr 1; funext u; simp only [hF]; ring
      rw [h1, htr, show (n : ℝ) * (ℓ * t) = n * ℓ * t by ring]
      set E := Real.exp (-(n * ℓ / 2)) with hE
      have hE0 : 0 < E := Real.exp_pos _
      have hE1 : E < 1 := hlt _ (by have h : 0 < (n : ℝ) * ℓ := (by positivity); linarith)
      have hsq : Real.exp (-(n * ℓ)) = E ^ 2 := by
        rw [hE, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hpow : Real.exp (-(ℓ / 2)) ^ n = E := by
        rw [hE, ← Real.exp_nat_mul]; congr 1; ring
      have hsh : Real.sinh ((n : ℝ) * ℓ / 2) = (E⁻¹ - E) / 2 := by
        rw [Real.sinh_eq, hE, Real.exp_neg, inv_inv]
      simp only [hc, stripMult, hsq, hpow, hsh]
      have h3 : E⁻¹ - E ≠ 0 := by
        have : 1 < E⁻¹ := (one_lt_inv₀ hE0).mpr hE1
        linarith
      have h4 : 1 - E ^ 2 ≠ 0 := by nlinarith
      field_simp
  rw [← (hasSum_factorPhase (Real.exp_pos _).le (hlt _ (by linarith)) t).tsum_eq]
  rw [← hpoint, ← hswap]
  exact tsum_congr fun n => (hterm n).symm


lemma summable_clausen_bound (ℓ : ℝ) : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2 * ℓ⁻¹) :=
  (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_right _

lemma abs_clausen_coeff_le {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ) (u : ℝ) :
    ‖(1 - Real.exp (-(n * ℓ))) / (n ^ 2 * ℓ) * Real.sin (n * ℓ * u)‖ ≤ 1 / (n : ℝ) ^ 2 * ℓ⁻¹ := by
  have h1 : 0 ≤ 1 - Real.exp (-(n * ℓ)) := by
    rw [sub_nonneg]; apply Real.exp_le_one_iff.mpr; have : (0 : ℝ) ≤ n * ℓ := by positivity
    linarith
  have h2 : 1 - Real.exp (-(n * ℓ)) ≤ 1 := by linarith [Real.exp_pos (-(n * ℓ))]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 - Real.exp (-(n * ℓ))) / (n ^ 2 * ℓ))]
  have hs := Real.abs_sin_le_one (n * ℓ * u)
  have hc : (1 - Real.exp (-(n * ℓ))) / (n ^ 2 * ℓ) ≤ 1 / (n : ℝ) ^ 2 * ℓ⁻¹ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [div_le_iff₀ (by positivity)]
      have : 1 / (n : ℝ) ^ 2 * ℓ⁻¹ * ((n : ℝ) ^ 2 * ℓ) = 1 := by field_simp
      linarith
  have hc0 : 0 ≤ (1 - Real.exp (-(n * ℓ))) / (n ^ 2 * ℓ) := by positivity
  nlinarith

lemma continuous_clausenCharge {ℓ : ℝ} (hℓ : 0 < ℓ) : Continuous (clausenCharge ℓ) :=
  continuous_tsum (fun n => by fun_prop) (summable_clausen_bound ℓ) (abs_clausen_coeff_le hℓ)

lemma abs_clausenCharge_le {ℓ : ℝ} (hℓ : 0 < ℓ) (u : ℝ) :
    |clausenCharge ℓ u| ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ 2 * ℓ⁻¹ := by
  rw [← Real.norm_eq_abs]
  exact tsum_of_norm_bounded (summable_clausen_bound ℓ).hasSum (abs_clausen_coeff_le hℓ · u)

lemma integrable_stripKernel_mul_clausen {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) :
    Integrable (fun u : ℝ => stripKernel (t - u) * clausenCharge ℓ u) := by
  have hK : Integrable (fun u : ℝ => stripKernel (t - u)) := integrable_stripKernel.comp_sub_left t
  refine Integrable.mono' (hK.mul_const (∑' n : ℕ, 1 / (n : ℝ) ^ 2 * ℓ⁻¹)) ?_
    (Filter.Eventually.of_forall fun u => ?_)
  · have hc := continuous_stripKernel
    have hA := continuous_clausenCharge hℓ
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stripKernel_pos _)]
    exact mul_le_mul_of_nonneg_left (abs_clausenCharge_le hℓ u) (stripKernel_pos _).le

/-- **The phase–charge law for the Euler sieve.** The prime phase at depth `X` on the critical line is the strip
average of the summed Clausen charges of the primes `p ≤ X` (each with `ℓ = log p`) on the pole line. -/
theorem primePhase_eq_strip_clausen (X : ℕ) (t : ℝ) :
    primePhase X t = ∫ u : ℝ, stripKernel (t - u) *
      ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, clausenCharge (Real.log p) u := by
  have hl : ∀ p ∈ (Finset.range (X + 1)).filter Nat.Prime, 0 < Real.log p :=
    fun p hp => Real.log_pos (prime_one_lt (Finset.mem_filter.mp hp).2)
  unfold primePhase
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum _ (fun p hp => integrable_stripKernel_mul_clausen (hl p hp) t)]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [prime_r_eq_exp (Finset.mem_filter.mp hp).2]
  exact factorPhase_eq_strip_clausen (hl p hp) t

end Generations
