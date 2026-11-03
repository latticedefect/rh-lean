import Mathlib
import Vendor.P2M.Definitions.Def_PositiveDefinite
import Vendor.P2M.Theorems.Thm_Bochner_fourierTransform_nonneg
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_Bochner_fourierTransform_integrable -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
p2m_open "BochnerIntegrable" -- rule WRAP: the root namespaces the file works in stay open

open MeasureTheory Complex Bochner
open scoped FourierTransform RealInnerProductSpace ENNReal

namespace BochnerIntegrable

/-- `Bochner.fourierTransform` is the real part of Mathlib's Fourier integral `𝓕`. -/
lemma ft_eq_re (f : ℝ → ℂ) (ξ : ℝ) :
    Bochner.fourierTransform f ξ = (𝓕 f ξ).re := by
  unfold Bochner.fourierTransform
  congr 1
  rw [Real.fourier_eq' f ξ]
  congr 1
  ext x
  rw [Real.inner_apply x ξ, smul_eq_mul]
  congr 2
  push_cast
  ring

/-- Hermitian symmetry of `f` transported to the Fourier integrand: `conj (F x) = F (-x)`. -/
lemma conj_integrand {f : ℝ → ℂ} (hf_pd : Bochner.IsPositiveDefinite f) (ξ x : ℝ) :
    (starRingEnd ℂ) (Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫) : ℂ) * Complex.I) • f x)
      = Complex.exp ((↑(-2 * Real.pi * ⟪(-x), ξ⟫) : ℂ) * Complex.I) • f (-x) := by
  rw [hf_pd.conj_neg x, Real.inner_apply x ξ, Real.inner_apply (-x) ξ]
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj]
  congr 2
  simp only [Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- The Fourier transform of a positive-definite function is real-valued. -/
lemma fourier_im_eq_zero {f : ℝ → ℂ} (hf_pd : Bochner.IsPositiveDefinite f) (ξ : ℝ) :
    (𝓕 f ξ).im = 0 := by
  have hconj : (starRingEnd ℂ) (𝓕 f ξ) = 𝓕 f ξ := by
    rw [Real.fourier_eq' f ξ, ← integral_conj]
    rw [show (fun x : ℝ => (starRingEnd ℂ)
        (Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫) : ℂ) * Complex.I) • f x))
        = (fun x : ℝ =>
          Complex.exp ((↑(-2 * Real.pi * ⟪(-x), ξ⟫) : ℂ) * Complex.I) • f (-x)) from
      funext (conj_integrand hf_pd ξ)]
    exact integral_neg_eq_self
      (fun x : ℝ => Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫) : ℂ) * Complex.I) • f x) volume
  exact Complex.conj_eq_iff_im.mp hconj

/-- Consequently `Bochner.fourierTransform f` is `𝓕 f` read as a real-valued function. -/
lemma ofReal_ft {f : ℝ → ℂ} (hf_pd : Bochner.IsPositiveDefinite f) (ξ : ℝ) :
    ((Bochner.fourierTransform f ξ : ℝ) : ℂ) = 𝓕 f ξ := by
  refine Complex.ext ?_ ?_
  · simp [ft_eq_re f ξ]
  · simp [fourier_im_eq_zero hf_pd ξ]


/-- A positive-definite function attains its maximum modulus at the origin. -/
lemma norm_le_zero_re {f : ℝ → ℂ} (hf_pd : Bochner.IsPositiveDefinite f) (x : ℝ) :
    ‖f x‖ ≤ (f 0).re := by
  rcases eq_or_ne (f x) 0 with h | h
  · simpa [h] using hf_pd.zero_nonneg
  · have hnx : ‖f x‖ ≠ 0 := norm_ne_zero_iff.mpr h
    set u : ℂ := -f x / (‖f x‖ : ℂ) with hu
    have h2 := (hf_pd 2 ![0, x] ![1, u]).2
    have hsum : (∑ i : Fin 2, ∑ j : Fin 2,
        starRingEnd ℂ (![(1 : ℂ), u] i) * ![(1 : ℂ), u] j *
          f (![(0 : ℝ), x] i - ![(0 : ℝ), x] j))
        = 2 * f 0 - 2 * (‖f x‖ : ℂ) := by
      have hfx : f (-x) = starRingEnd ℂ (f x) := hf_pd.conj_neg x
      have hnc : (‖f x‖ : ℂ) ≠ 0 := by exact_mod_cast hnx
      have hmulconj : f x * starRingEnd ℂ (f x) = ((‖f x‖ : ℂ)) ^ 2 := by
        rw [Complex.mul_conj]
        norm_cast
        rw [Complex.normSq_eq_norm_sq]
      have hconju : starRingEnd ℂ u = -starRingEnd ℂ (f x) / (‖f x‖ : ℂ) := by
        rw [hu]
        simp [Complex.conj_ofReal]
      have h1 : u * starRingEnd ℂ u = 1 := by
        rw [hu, hconju]
        field_simp
        rw [Complex.mul_conj]
        norm_cast
        rw [Complex.normSq_eq_norm_sq]
      have h2' : u * starRingEnd ℂ (f x) = -(‖f x‖ : ℂ) := by
        rw [hu]
        field_simp
        rw [Complex.mul_conj]
        norm_cast
        rw [Complex.normSq_eq_norm_sq]
      have h3 : starRingEnd ℂ u * f x = -(‖f x‖ : ℂ) := by
        rw [hconju]
        field_simp
        rw [mul_comm, Complex.mul_conj]
        norm_cast
        rw [Complex.normSq_eq_norm_sq]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_one, one_mul, sub_self, sub_zero, zero_sub, hfx]
      linear_combination h2' + h3 + f 0 * h1
    rw [hsum] at h2
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at h2
    norm_num at h2
    linarith


/-- Self-adjointness of the Fourier transform on `ℝ`, in multiplicative form. -/
lemma mult_formula {f g : ℝ → ℂ} (hf : Integrable f volume) (hg : Integrable g volume) :
    ∫ ξ : ℝ, (𝓕 f ξ) * g ξ = ∫ x : ℝ, f x * (𝓕 g x) := by
  have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by ext; simp
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hf hg
  rw [hflip] at h
  simp only [smul_eq_mul] at h
  exact h


/-- The complex Gaussian `exp (-π c ξ²)`, the damping factor. -/
noncomputable def gauss (c : ℝ) : ℝ → ℂ :=
  fun ξ => Complex.exp (-(Real.pi : ℂ) * (c : ℂ) * (ξ : ℂ) ^ 2)

/-- Its Fourier transform, as a real-valued function: a probability density. -/
noncomputable def gaussKer (c : ℝ) : ℝ → ℝ :=
  fun x => (Real.sqrt c)⁻¹ * Real.exp (-(Real.pi / c) * x ^ 2)

lemma gauss_integrable {c : ℝ} (hc : 0 < c) : Integrable (gauss c) volume := by
  have hB : 0 < ((Real.pi : ℂ) * (c : ℂ)).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    simp
    positivity
  have h := integrable_cexp_quadratic hB 0 0
  simp only [zero_mul, add_zero] at h
  have heq : gauss c = fun x : ℝ => Complex.exp (-((Real.pi : ℂ) * (c : ℂ)) * (x : ℂ) ^ 2) := by
    funext x
    unfold gauss
    congr 1
    ring
  rw [heq]
  exact h

lemma fourier_gauss {c : ℝ} (hc : 0 < c) (x : ℝ) :
    𝓕 (gauss c) x = ((gaussKer c x : ℝ) : ℂ) := by
  have hb : 0 < ((c : ℂ)).re := by simpa using hc
  have h := congrFun (fourier_gaussian_pi (b := (c : ℂ)) hb) x
  have hg : gauss c = fun x : ℝ => Complex.exp (-(Real.pi : ℂ) * (c : ℂ) * (x : ℂ) ^ 2) := rfl
  rw [hg, h]
  have hsqrt : ((c : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt c : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hc.le]
    norm_num
  rw [hsqrt]
  simp only [gaussKer, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp]
  congr 1
  · rw [one_div]
  · congr 1
    push_cast
    ring


lemma gaussKer_nonneg (c : ℝ) (x : ℝ) : 0 ≤ gaussKer c x := by
  unfold gaussKer
  positivity

lemma gaussKer_integrable {c : ℝ} (hc : 0 < c) : Integrable (gaussKer c) volume := by
  unfold gaussKer
  exact (integrable_exp_neg_mul_sq (by positivity : (0:ℝ) < Real.pi / c)).const_mul _

/-- The Gaussian kernel is a probability density. -/
lemma gaussKer_integral_one {c : ℝ} (hc : 0 < c) : ∫ x : ℝ, gaussKer c x = 1 := by
  unfold gaussKer
  rw [integral_const_mul, integral_gaussian,
    show Real.pi / (Real.pi / c) = c by field_simp,
    inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hc))]


lemma gauss_ofReal (c ξ : ℝ) :
    gauss c ξ = ((Real.exp (-(Real.pi * c) * ξ ^ 2) : ℝ) : ℂ) := by
  unfold gauss
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- The damped integral equals a Gaussian average of `f`. -/
lemma damped_eq {f : ℝ → ℂ} (hf_int : Integrable f volume)
    (hf_pd : Bochner.IsPositiveDefinite f) {c : ℝ} (hc : 0 < c) :
    ((∫ ξ : ℝ, Bochner.fourierTransform f ξ * Real.exp (-(Real.pi * c) * ξ ^ 2) : ℝ) : ℂ)
      = ∫ x : ℝ, f x * ((gaussKer c x : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  rw [show (fun ξ : ℝ =>
      ((Bochner.fourierTransform f ξ * Real.exp (-(Real.pi * c) * ξ ^ 2) : ℝ) : ℂ))
      = fun ξ : ℝ => 𝓕 f ξ * gauss c ξ from
    funext fun ξ => by rw [gauss_ofReal, ← ofReal_ft hf_pd ξ]; push_cast; ring]
  rw [mult_formula hf_int (gauss_integrable hc)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    dsimp only; rw [fourier_gauss hc x])

/-- The damped integrals are bounded by `(f 0).re`, uniformly in the damping parameter. -/
lemma damped_bound {f : ℝ → ℂ} (hf_int : Integrable f volume)
    (hf_pd : Bochner.IsPositiveDefinite f) {c : ℝ} (hc : 0 < c) :
    |∫ ξ : ℝ, Bochner.fourierTransform f ξ * Real.exp (-(Real.pi * c) * ξ ^ 2)|
      ≤ (f 0).re := by
  have hker_meas : Continuous (gaussKer c) := by
    unfold gaussKer; fun_prop
  have hbdd : ∀ x : ℝ, gaussKer c x ≤ (Real.sqrt c)⁻¹ := by
    intro x
    unfold gaussKer
    have hexp : Real.exp (-(Real.pi / c) * x ^ 2) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have : 0 ≤ (Real.pi / c) * x ^ 2 := by positivity
      linarith
    calc (Real.sqrt c)⁻¹ * Real.exp (-(Real.pi / c) * x ^ 2)
        ≤ (Real.sqrt c)⁻¹ * 1 := by
          exact mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (Real.sqrt c)⁻¹ := mul_one _
  -- the product `‖f‖ * gaussKer` is integrable
  have hint1 : Integrable (fun x : ℝ => ‖f x‖ * gaussKer c x) volume := by
    refine Integrable.mono' (hf_int.norm.const_mul (Real.sqrt c)⁻¹)
      (hf_int.aestronglyMeasurable.norm.mul hker_meas.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (gaussKer_nonneg c x)),
      mul_comm ((Real.sqrt c)⁻¹)]
    exact mul_le_mul_of_nonneg_left (hbdd x) (norm_nonneg _)
  have hstep : ‖∫ x : ℝ, f x * ((gaussKer c x : ℝ) : ℂ)‖ ≤ (f 0).re := by
    calc ‖∫ x : ℝ, f x * ((gaussKer c x : ℝ) : ℂ)‖
        ≤ ∫ x : ℝ, ‖f x * ((gaussKer c x : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
      _ = ∫ x : ℝ, ‖f x‖ * gaussKer c x := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (gaussKer_nonneg c x)]
      _ ≤ ∫ x : ℝ, (f 0).re * gaussKer c x := by
          refine integral_mono hint1 ((gaussKer_integrable hc).const_mul _) fun x => ?_
          exact mul_le_mul_of_nonneg_right (norm_le_zero_re hf_pd x) (gaussKer_nonneg c x)
      _ = (f 0).re := by rw [integral_const_mul, gaussKer_integral_one hc, mul_one]
  rw [show |∫ ξ : ℝ, Bochner.fourierTransform f ξ * Real.exp (-(Real.pi * c) * ξ ^ 2)|
      = ‖((∫ ξ : ℝ, Bochner.fourierTransform f ξ * Real.exp (-(Real.pi * c) * ξ ^ 2) : ℝ) : ℂ)‖
      from by rw [Complex.norm_real, Real.norm_eq_abs],
    damped_eq hf_int hf_pd hc]
  exact hstep


lemma ft_continuous {f : ℝ → ℂ} (hf_int : Integrable f volume) :
    Continuous (Bochner.fourierTransform f) := by
  have hFTcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf_int
  have hre : Bochner.fourierTransform f = fun ξ => (𝓕 f ξ).re := funext (ft_eq_re f)
  rw [hre]
  exact Complex.continuous_re.comp hFTcont

/-- The Fourier transform is bounded by the `L¹` norm of `f`. -/
lemma ft_bdd {f : ℝ → ℂ} (hf_int : Integrable f volume) (ξ : ℝ) :
    |Bochner.fourierTransform f ξ| ≤ ∫ x : ℝ, ‖f x‖ := by
  have hnorm : ‖𝓕 f ξ‖ ≤ ∫ x : ℝ, ‖f x‖ := by
    rw [Real.fourier_eq f ξ]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      simp [Circle.norm_smul])
  calc |Bochner.fourierTransform f ξ| = |(𝓕 f ξ).re| := by rw [ft_eq_re f ξ]
    _ ≤ ‖𝓕 f ξ‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ x : ℝ, ‖f x‖ := hnorm

/-- The Gaussian-damped transform is integrable. -/
lemma damped_integrable {f : ℝ → ℂ} (hf_int : Integrable f volume) {c : ℝ} (hc : 0 < c) :
    Integrable (fun ξ : ℝ => Bochner.fourierTransform f ξ *
      Real.exp (-(Real.pi * c) * ξ ^ 2)) volume := by
  set M : ℝ := ∫ x : ℝ, ‖f x‖ with hM
  refine Integrable.mono'
    ((integrable_exp_neg_mul_sq (by positivity : (0:ℝ) < Real.pi * c)).const_mul M)
    (((ft_continuous hf_int).aestronglyMeasurable).mul
      (by fun_prop : Continuous fun ξ : ℝ => Real.exp (-(Real.pi * c) * ξ ^ 2)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_right (ft_bdd hf_int ξ) (Real.exp_nonneg _)


/-- Child B, granted the nonnegativity of the transform. -/
theorem integrable_of_nonneg {f : ℝ → ℂ} (hf_int : Integrable f volume)
    (hf_pd : Bochner.IsPositiveDefinite f)
    (hnn : ∀ ξ, 0 ≤ Bochner.fourierTransform f ξ) :
    Integrable (Bochner.fourierTransform f) volume := by
  have hτcont : Continuous (Bochner.fourierTransform f) := ft_continuous hf_int
  refine ⟨hτcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn)]
  set c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hc
  have hcpos : ∀ n, 0 < c n := fun n => by positivity
  set u : ℕ → ℝ → ℝ≥0∞ := fun n ξ =>
    ENNReal.ofReal (Bochner.fourierTransform f ξ * Real.exp (-(Real.pi * c n) * ξ ^ 2)) with hu
  have hmeas : ∀ n, Measurable (u n) :=
    fun n => ENNReal.measurable_ofReal.comp (hτcont.mul (by fun_prop)).measurable
  -- pointwise: the damped values increase to the undamped one
  have hptwise : ∀ ξ, Filter.liminf (fun n => u n ξ) Filter.atTop
      = ENNReal.ofReal (Bochner.fourierTransform f ξ) := by
    intro ξ
    have h0 : Filter.Tendsto (fun n : ℕ => -(Real.pi * c n) * ξ ^ 2) Filter.atTop (nhds 0) := by
      have hz : Filter.Tendsto c Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using ((hz.const_mul Real.pi).neg.mul_const (ξ ^ 2))
    have h1 : Filter.Tendsto (fun n : ℕ => Real.exp (-(Real.pi * c n) * ξ ^ 2))
        Filter.atTop (nhds 1) := by
      have hcomp := (Real.continuous_exp.tendsto 0).comp h0
      simpa [Function.comp_def] using hcomp
    have htend : Filter.Tendsto
        (fun n : ℕ => Bochner.fourierTransform f ξ * Real.exp (-(Real.pi * c n) * ξ ^ 2))
        Filter.atTop (nhds (Bochner.fourierTransform f ξ)) := by
      simpa using h1.const_mul (Bochner.fourierTransform f ξ)
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend).liminf_eq
  -- each damped integral is bounded by `(f 0).re`
  have hbound : ∀ n, ∫⁻ ξ : ℝ, u n ξ ≤ ENNReal.ofReal ((f 0).re) := by
    intro n
    have hint := damped_integrable hf_int (hcpos n)
    have hnn' : 0 ≤ᵐ[volume]
        (fun ξ : ℝ => Bochner.fourierTransform f ξ * Real.exp (-(Real.pi * c n) * ξ ^ 2)) :=
      Filter.Eventually.of_forall fun ξ => mul_nonneg (hnn ξ) (Real.exp_nonneg _)
    rw [hu]
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn']
    refine ENNReal.ofReal_le_ofReal ?_
    exact (le_abs_self _).trans (damped_bound hf_int hf_pd (hcpos n))
  calc ∫⁻ ξ : ℝ, ENNReal.ofReal (Bochner.fourierTransform f ξ)
      = ∫⁻ ξ : ℝ, Filter.liminf (fun n => u n ξ) Filter.atTop :=
        lintegral_congr fun ξ => (hptwise ξ).symm
    _ ≤ Filter.liminf (fun n => ∫⁻ ξ : ℝ, u n ξ) Filter.atTop := lintegral_liminf_le hmeas
    _ ≤ ENNReal.ofReal ((f 0).re) :=
        Filter.liminf_le_of_frequently_le (Filter.Frequently.of_forall hbound)
    _ < ⊤ := ENNReal.ofReal_lt_top


end BochnerIntegrable

open BochnerIntegrable

theorem solution
    (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_int : Integrable f (volume : Measure ℝ))
    (hf_pd : IsPositiveDefinite f) :
    Integrable (fourierTransform f) (volume : Measure ℝ) :=
  integrable_of_nonneg hf_int hf_pd
    (Bochner.fourierTransform_nonneg f hf_cont hf_int hf_pd)
