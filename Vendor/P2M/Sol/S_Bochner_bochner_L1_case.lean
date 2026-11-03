import Mathlib
import Vendor.P2M.Definitions.Def_PositiveDefinite
import Vendor.P2M.Theorems.Thm_Bochner_fourierTransform_nonneg
import Vendor.P2M.Theorems.Thm_Bochner_fourierTransform_integrable
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_Bochner_bochner_L1_case -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
p2m_open "BochnerReduction" -- rule WRAP: the root namespaces the file works in stay open

open MeasureTheory Complex Bochner
open scoped FourierTransform RealInnerProductSpace

namespace BochnerReduction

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
lemma conj_integrand {f : ℝ → ℂ} (hf_pd : IsPositiveDefinite f) (ξ x : ℝ) :
    (starRingEnd ℂ) (Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫) : ℂ) * Complex.I) • f x)
      = Complex.exp ((↑(-2 * Real.pi * ⟪(-x), ξ⟫) : ℂ) * Complex.I) • f (-x) := by
  rw [hf_pd.conj_neg x, Real.inner_apply x ξ, Real.inner_apply (-x) ξ]
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj]
  congr 2
  simp only [Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- The Fourier transform of a positive-definite function is real-valued. -/
lemma fourier_im_eq_zero {f : ℝ → ℂ} (hf_pd : IsPositiveDefinite f) (ξ : ℝ) :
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
lemma ofReal_ft {f : ℝ → ℂ} (hf_pd : IsPositiveDefinite f) (ξ : ℝ) :
    ((Bochner.fourierTransform f ξ : ℝ) : ℂ) = 𝓕 f ξ := by
  refine Complex.ext ?_ ?_
  · simp [ft_eq_re f ξ]
  · simp [fourier_im_eq_zero hf_pd ξ]

end BochnerReduction

open BochnerReduction

theorem solution
    (f : ℝ → ℂ) (hf_cont : Continuous f) (hf_int : Integrable f (volume : Measure ℝ))
    (hf_pd : IsPositiveDefinite f) (hf0 : f 0 = 1) :
    Continuous (fourierTransform f) ∧
      (∀ ξ : ℝ, 0 ≤ fourierTransform f ξ) ∧
      (∫ ξ : ℝ, fourierTransform f ξ = 1) ∧
      (∀ x : ℝ, f x =
        ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ * x) * (fourierTransform f ξ : ℂ)) := by
  -- `𝓕 f` is continuous because `f` is integrable.
  have hFTcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf_int
  -- Child lemma B, transported from the real-valued `fourierTransform` to `𝓕 f`.
  have hτint : Integrable (Bochner.fourierTransform f) (volume : Measure ℝ) :=
    Bochner.fourierTransform_integrable f hf_cont hf_int hf_pd
  have hFTint : Integrable (𝓕 f) (volume : Measure ℝ) := by
    have heq : (𝓕 f) = fun ξ => ((Bochner.fourierTransform f ξ : ℝ) : ℂ) :=
      funext fun ξ => (ofReal_ft hf_pd ξ).symm
    rw [heq]
    exact hτint.ofReal
  -- Mathlib's Fourier inversion now applies.
  have hinv : 𝓕⁻ (𝓕 f) = f := hf_cont.fourierInv_fourier_eq hf_int hFTint
  have h4 : ∀ x : ℝ, f x =
      ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ * x) *
        (Bochner.fourierTransform f ξ : ℂ) := by
    intro x
    have key : (𝓕⁻ (𝓕 f)) x =
        ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ξ * x) *
          (Bochner.fourierTransform f ξ : ℂ) := by
      rw [Real.fourierInv_eq' (𝓕 f) x]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [ofReal_ft hf_pd ξ, Real.inner_apply ξ x, smul_eq_mul]
      congr 2
      push_cast
      ring
    rw [← key, hinv]
  refine ⟨?_, Bochner.fourierTransform_nonneg f hf_cont hf_int hf_pd, ?_, h4⟩
  · have hre : Bochner.fourierTransform f = fun ξ => (𝓕 f ξ).re := funext (ft_eq_re f)
    rw [hre]
    exact Complex.continuous_re.comp hFTcont
  · -- Total mass: evaluate the inversion formula at `x = 0` and use `f 0 = 1`.
    have h0 := (h4 0).symm
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h0
    rw [integral_complex_ofReal] at h0
    exact_mod_cast h0.trans hf0
