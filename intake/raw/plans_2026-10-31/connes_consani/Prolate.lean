import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The prolate operator and the Slepian commutation (CC / Connes–Moscovici notation)

`W_λ f = −((λ² − x²) f')' + (2πλx)² f` on smooth functions of the additive line, with the Fourier
transform `𝓕 f(y) = ∫ f(x) e^{−2πixy} dx` (Mathlib's).

Proved here (direct computation, no spectral theory):
* `prolateOp_expand`            `W f = (x² − λ²) f'' + 2x f' + (2πλx)² f`
* `kernel_miracle`              `W_x e^{−2πixy} = W_y e^{−2πixy}`   (the Slepian miracle at the level of the kernel)
* `prolateOp_sym_interval`      `∫_{−λ}^{λ} (W f) g = ∫_{−λ}^{λ} f (W g)` for **all** `C²` `f, g`
                                (no boundary condition: this is the commutation of `W` with the time-limiting `P_λ`)
* `prolateOp_sym`               `∫ (W f) g = ∫ f (W g)` for `C^∞` `f` with compact support
* `fourier_prolateOp`           `𝓕 (W f) = W (𝓕 f)` for `C^∞` compactly supported `f`  (commutation with `𝔽`,
                                hence with the band-limiting `P̂_λ = 𝔽 P_λ 𝔽⁻¹`).
-/

open MeasureTheory Real Complex

namespace RH.Thesis.CC.Prolate

/-- The prolate operator `W_λ f = −((λ² − x²) f')' + (2πλx)² f`. -/
noncomputable def prolateOp (l : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(deriv (fun t : ℝ => (((l ^ 2 - t ^ 2 : ℝ)) : ℂ) * deriv f t) x) + (((2 * π * l * x) ^ 2 : ℝ) : ℂ) * f x

/-- Expanded form. -/
theorem prolateOp_expand (l : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : ℝ) :
    prolateOp l f x = (((x ^ 2 - l ^ 2 : ℝ)) : ℂ) * deriv (deriv f) x + ((2 * x : ℝ) : ℂ) * deriv f x
      + (((2 * π * l * x) ^ 2 : ℝ) : ℂ) * f x := by
  have h1 : Differentiable ℝ (deriv f) := by
    exact ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp))
  have hd : HasDerivAt (fun t : ℝ => (((l ^ 2 - t ^ 2 : ℝ)) : ℂ) * deriv f t)
      ((((-(2 * x)) : ℝ) : ℂ) * deriv f x + (((l ^ 2 - x ^ 2 : ℝ)) : ℂ) * deriv (deriv f) x) x := by
    have a : HasDerivAt (fun t : ℝ => (((l ^ 2 - t ^ 2 : ℝ)) : ℂ)) (((-(2 * x) : ℝ)) : ℂ) x := by
      have := ((hasDerivAt_pow 2 x).const_sub (l ^ 2)).ofReal_comp
      simpa using this
    exact a.mul (h1 x).hasDerivAt
  unfold prolateOp
  rw [hd.deriv]
  push_cast
  ring


lemma contDiff_cexp_mul (c : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => cexp (c * (t : ℂ))) :=
  Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

lemma hasDerivAt_cexp_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => cexp (c * (t : ℂ))) (c * cexp (c * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
  have := h1.cexp
  convert this using 1; ring

lemma deriv_cexp_mul (c : ℂ) : deriv (fun t : ℝ => cexp (c * (t : ℂ))) = fun t : ℝ => c * cexp (c * (t : ℂ)) :=
  funext fun t => (hasDerivAt_cexp_mul c t).deriv

lemma deriv_const_mul_cexp (c : ℂ) :
    deriv (fun t : ℝ => c * cexp (c * (t : ℂ))) = fun t : ℝ => c * (c * cexp (c * (t : ℂ))) :=
  funext fun t => ((hasDerivAt_cexp_mul c t).const_mul c).deriv

/-- `W` on a complex exponential. -/
theorem prolateOp_cexp (l : ℝ) (c : ℂ) (x : ℝ) :
    prolateOp l (fun t : ℝ => cexp (c * (t : ℂ))) x
      = ((((x ^ 2 - l ^ 2 : ℝ)) : ℂ) * c ^ 2 + ((2 * x : ℝ) : ℂ) * c + (((2 * π * l * x) ^ 2 : ℝ) : ℂ))
          * cexp (c * (x : ℂ)) := by
  rw [prolateOp_expand l (contDiff_cexp_mul c) x, deriv_cexp_mul, deriv_const_mul_cexp]
  ring

/-- **The Slepian miracle at the level of the kernel**: `W_x e^{−2πixy} = W_y e^{−2πixy}`. -/
theorem kernel_miracle (l x y : ℝ) :
    prolateOp l (fun t : ℝ => cexp ((-(2 * π * I * y)) * (t : ℂ))) x
      = prolateOp l (fun t : ℝ => cexp ((-(2 * π * I * x)) * (t : ℂ))) y := by
  rw [prolateOp_cexp, prolateOp_cexp]
  have e : cexp ((-(2 * π * I * y)) * (x : ℂ)) = cexp ((-(2 * π * I * x)) * (y : ℂ)) := by
    congr 1; ring
  rw [e]
  congr 1
  push_cast
  have hI : I ^ 2 = -1 := Complex.I_sq
  linear_combination (4 * (π : ℂ) ^ 2 * (l : ℂ) ^ 2 * ((x : ℂ) ^ 2 - (y : ℂ) ^ 2)) * hI

lemma deriv_smooth {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

lemma hasDerivAt_of_smooth {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : ℝ) :
    HasDerivAt f (deriv f x) x :=
  ((contDiff_infty_iff_deriv.mp hf).1 x).hasDerivAt

/-- Lagrange identity: `(W f) g − f (W g) = −d/dx[(λ² − x²)(f'g − fg')]`. -/
theorem prolate_lagrange (l : ℝ) {f g : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((l ^ 2 - t ^ 2 : ℝ)) : ℂ) * (deriv f t * g t - f t * deriv g t))
      (-(prolateOp l f x * g x - f x * prolateOp l g x)) x := by
  have a : HasDerivAt (fun t : ℝ => (((l ^ 2 - t ^ 2 : ℝ)) : ℂ)) (((-(2 * x) : ℝ)) : ℂ) x := by
    have := ((hasDerivAt_pow 2 x).const_sub (l ^ 2)).ofReal_comp
    simpa using this
  have hf1 := hasDerivAt_of_smooth hf x
  have hg1 := hasDerivAt_of_smooth hg x
  have hf2 := hasDerivAt_of_smooth (deriv_smooth hf) x
  have hg2 := hasDerivAt_of_smooth (deriv_smooth hg) x
  have b := (hf2.mul hg1).sub (hf1.mul hg2)
  have u := a.mul b
  refine u.congr_deriv ?_
  rw [prolateOp_expand l hf x, prolateOp_expand l hg x]
  simp only [Pi.sub_apply, Pi.mul_apply]
  push_cast
  ring

lemma continuous_prolateOp (l : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Continuous (prolateOp l f) := by
  have e : prolateOp l f = fun x => (((x ^ 2 - l ^ 2 : ℝ)) : ℂ) * deriv (deriv f) x + ((2 * x : ℝ) : ℂ) * deriv f x
      + (((2 * π * l * x) ^ 2 : ℝ) : ℂ) * f x := funext (prolateOp_expand l hf)
  rw [e]
  have h0 := hf.continuous
  have h1 := (deriv_smooth hf).continuous
  have h2 := (deriv_smooth (deriv_smooth hf)).continuous
  fun_prop

/-- **`W_λ` commutes with the time-limiting projection `P_λ`** (in form sense): for *all* smooth `f, g` (no boundary
condition), `∫_{−λ}^{λ} (W f) g = ∫_{−λ}^{λ} f (W g)`, because the weight `λ² − x²` kills the boundary terms. -/
theorem prolateOp_sym_interval (l : ℝ) {f g : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∫ x in (-l)..l, prolateOp l f x * g x = ∫ x in (-l)..l, f x * prolateOp l g x := by
  have c1 : Continuous (fun x => prolateOp l f x * g x) := (continuous_prolateOp l hf).mul hg.continuous
  have c2 : Continuous (fun x => f x * prolateOp l g x) := hf.continuous.mul (continuous_prolateOp l hg)
  rw [← sub_eq_zero, ← intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -l) (b := l)
    (f := fun t : ℝ => (((l ^ 2 - t ^ 2 : ℝ)) : ℂ) * (deriv f t * g t - f t * deriv g t))
    (f' := fun x => -(prolateOp l f x * g x - f x * prolateOp l g x))
    (fun x _ => prolate_lagrange l hf hg x)
    ((c1.sub c2).neg.intervalIntegrable _ _)
  have h0 : (((l ^ 2 - l ^ 2 : ℝ)) : ℂ) = 0 := by simp
  have h1 : (((l ^ 2 - (-l) ^ 2 : ℝ)) : ℂ) = 0 := by simp
  simp only [h0, h1, zero_mul, sub_zero] at key
  rw [intervalIntegral.integral_neg] at key
  simpa using key


/-- **Global symmetry of `W_λ`** for `f` smooth with compact support and `g` smooth. -/
theorem prolateOp_sym (l : ℝ) {f g : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∫ x, prolateOp l f x * g x = ∫ x, f x * prolateOp l g x := by
  have c1 : Continuous (fun x => prolateOp l f x * g x) := (continuous_prolateOp l hf).mul hg.continuous
  have c2 : Continuous (fun x => f x * prolateOp l g x) := hf.continuous.mul (continuous_prolateOp l hg)
  have hc' : HasCompactSupport (deriv f) := hc.deriv
  have s1 : HasCompactSupport (fun x => prolateOp l f x * g x) := by
    have : HasCompactSupport (prolateOp l f) := by
      have e : prolateOp l f = fun x => (((x ^ 2 - l ^ 2 : ℝ)) : ℂ) * deriv (deriv f) x
          + ((2 * x : ℝ) : ℂ) * deriv f x + (((2 * π * l * x) ^ 2 : ℝ) : ℂ) * f x := funext (prolateOp_expand l hf)
      rw [e]
      exact ((hc'.deriv.mul_left).add hc'.mul_left).add hc.mul_left
    exact this.mul_right
  have s2 : HasCompactSupport (fun x => f x * prolateOp l g x) := hc.mul_right
  have i1 : Integrable (fun x => prolateOp l f x * g x) := c1.integrable_of_hasCompactSupport s1
  have i2 : Integrable (fun x => f x * prolateOp l g x) := c2.integrable_of_hasCompactSupport s2
  rw [← sub_eq_zero, ← integral_sub i1 i2]
  have hu : HasCompactSupport (fun t : ℝ => (((l ^ 2 - t ^ 2 : ℝ)) : ℂ) * (deriv f t * g t - f t * deriv g t)) :=
    (hc'.mul_right.sub hc.mul_right).mul_left
  have key := integral_of_hasDerivAt_of_tendsto (m := 0) (n := 0)
    (f := fun t : ℝ => (((l ^ 2 - t ^ 2 : ℝ)) : ℂ) * (deriv f t * g t - f t * deriv g t))
    (f' := fun x => -(prolateOp l f x * g x - f x * prolateOp l g x))
    (fun x => prolate_lagrange l hf hg x)
    ((i1.sub i2).neg)
    (hu.is_zero_at_infty.mono_left atBot_le_cocompact) (hu.is_zero_at_infty.mono_left atTop_le_cocompact)
  rw [integral_neg] at key
  simpa using key


section fourier

open scoped FourierTransform

lemma fourier_eq_int (φ : ℝ → ℂ) (y : ℝ) :
    𝓕 φ y = ∫ x : ℝ, cexp ((-(2 * π * I * y)) * (x : ℂ)) * φ x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1; funext x
  rw [smul_eq_mul]; congr 2; push_cast; ring

/-- compactly supported smooth. -/
structure CS (φ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) φ
  supp : HasCompactSupport φ

lemma CS.integrable {φ : ℝ → ℂ} (h : CS φ) : Integrable φ :=
  h.smooth.continuous.integrable_of_hasCompactSupport h.supp

lemma CS.mulx {φ : ℝ → ℂ} (h : CS φ) (c : ℂ) : CS (fun x : ℝ => (c * (x : ℂ)) * φ x) :=
  ⟨(contDiff_const.mul Complex.ofRealCLM.contDiff).mul h.smooth, h.supp.mul_left⟩

lemma deriv_fourier_cs {φ : ℝ → ℂ} (h : CS φ) :
    deriv (𝓕 φ) = 𝓕 (fun x : ℝ => (-(2 * π * I) * (x : ℂ)) * φ x) := by
  have h1 : Integrable φ := h.integrable
  have h2 : Integrable (fun x : ℝ => (x : ℝ) • φ x) := by
    have := (h.mulx 1).integrable
    simpa [Complex.real_smul] using this
  have := Real.deriv_fourier h1 h2
  rw [this]
  congr 1; funext x
  simp only [smul_eq_mul, Complex.real_smul]
  ring_nf


lemma CS.contDiff_fourier {φ : ℝ → ℂ} (h : CS φ) : ContDiff ℝ (⊤ : ℕ∞) (𝓕 φ) := by
  apply Real.contDiff_fourier
  intro n _
  have hc : Continuous (fun v : ℝ => ‖v‖ ^ n * ‖φ v‖) := by
    have := h.smooth.continuous
    fun_prop
  apply hc.integrable_of_hasCompactSupport
  exact (h.supp.norm).mul_left

/-- **Slepian: `W_λ` commutes with the Fourier transform**, for smooth compactly supported `f`:
`𝓕 (W f) = W (𝓕 f)`.  (Hence it commutes with `P̂_λ = 𝔽 P_λ 𝔽⁻¹` on these functions, given `prolateOp_sym_interval`.) -/
theorem fourier_prolateOp (l : ℝ) {f : ℝ → ℂ} (hf : CS f) (y : ℝ) :
    𝓕 (prolateOp l f) y = prolateOp l (𝓕 f) y := by
  set ek : ℝ → ℂ := fun x => cexp ((-(2 * π * I * y)) * (x : ℂ)) with hek
  have hekS : ContDiff ℝ (⊤ : ℕ∞) ek := contDiff_cexp_mul _
  -- left side
  have hL : 𝓕 (prolateOp l f) y = ∫ x, f x * prolateOp l ek x := by
    rw [fourier_eq_int, ← prolateOp_sym l hf.smooth hf.supp hekS]
    congr 1; funext x; simp only [hek]; ring
  -- right side
  have h1 : CS (fun x : ℝ => (-(2 * π * I) * (x : ℂ)) * f x) := hf.mulx _
  have h2 : CS (fun x : ℝ => (-(2 * π * I) * (x : ℂ)) * ((-(2 * π * I) * (x : ℂ)) * f x)) := h1.mulx _
  have hF1 : deriv (𝓕 f) = 𝓕 (fun x : ℝ => (-(2 * π * I) * (x : ℂ)) * f x) := deriv_fourier_cs hf
  have hF2 : deriv (deriv (𝓕 f)) = 𝓕 (fun x : ℝ => (-(2 * π * I) * (x : ℂ)) * ((-(2 * π * I) * (x : ℂ)) * f x)) := by
    rw [hF1]; exact deriv_fourier_cs h1
  rw [prolateOp_expand l hf.contDiff_fourier, hF2, hF1, fourier_eq_int (fun x : ℝ => (-(2 * π * I) * (x : ℂ)) * ((-(2 * π * I) * (x : ℂ)) * f x)),
    fourier_eq_int (fun x : ℝ => (-(2 * π * I) * (x : ℂ)) * f x), fourier_eq_int f, hL]
  have i0 : Integrable (fun x : ℝ => ek x * f x) := by
    have : Continuous (fun x : ℝ => ek x * f x) := hekS.continuous.mul hf.smooth.continuous
    exact this.integrable_of_hasCompactSupport hf.supp.mul_left
  have i1 : Integrable (fun x : ℝ => ek x * ((-(2 * π * I) * (x : ℂ)) * f x)) := by
    have : Continuous (fun x : ℝ => ek x * ((-(2 * π * I) * (x : ℂ)) * f x)) := hekS.continuous.mul h1.smooth.continuous
    exact this.integrable_of_hasCompactSupport h1.supp.mul_left
  have i2 : Integrable (fun x : ℝ => ek x * ((-(2 * π * I) * (x : ℂ)) * ((-(2 * π * I) * (x : ℂ)) * f x))) := by
    have : Continuous (fun x : ℝ => ek x * ((-(2 * π * I) * (x : ℂ)) * ((-(2 * π * I) * (x : ℂ)) * f x))) :=
      hekS.continuous.mul h2.smooth.continuous
    exact this.integrable_of_hasCompactSupport h2.supp.mul_left
  have hint : ∫ x, f x * prolateOp l ek x
      = ∫ x, ((((y ^ 2 - l ^ 2 : ℝ)) : ℂ) * (ek x * ((-(2 * π * I) * (x : ℂ)) * ((-(2 * π * I) * (x : ℂ)) * f x)))
          + ((2 * y : ℝ) : ℂ) * (ek x * ((-(2 * π * I) * (x : ℂ)) * f x)))
          + (((2 * π * l * y) ^ 2 : ℝ) : ℂ) * (ek x * f x) := by
    congr 1; funext x
    simp only [hek, prolateOp_cexp]
    push_cast
    have hI : I ^ 2 = -1 := Complex.I_sq
    linear_combination (f x * cexp (-(2 * π * I * y) * x) * (4 * (π : ℂ) ^ 2 * (l : ℂ) ^ 2 * ((x : ℂ) ^ 2 - (y : ℂ) ^ 2)
      + 0)) * hI
  have e2 := integral_add ((i2.const_mul (((y ^ 2 - l ^ 2 : ℝ)) : ℂ)).add (i1.const_mul (((2 * y : ℝ)) : ℂ)))
    (i0.const_mul ((((2 * π * l * y) ^ 2 : ℝ)) : ℂ))
  have e1 := integral_add (i2.const_mul (((y ^ 2 - l ^ 2 : ℝ)) : ℂ)) (i1.const_mul (((2 * y : ℝ)) : ℂ))
  simp only [Pi.add_apply] at e2 e1
  rw [hint, e2, e1, integral_const_mul, integral_const_mul, integral_const_mul]

end fourier

end RH.Thesis.CC.Prolate
