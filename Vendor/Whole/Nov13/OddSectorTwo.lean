-- VENDORED from intake/raw/plans_2026-11-13/levinson_step/OddSectorTwo.lean@b64d42b5 (whole file, sealed as it is; source sha256 2bfabcf0825702c283220673a24d7b513b66b6dc03062b220b777347bf7ec05d): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own. The odd sector of the stationary Weil form at level 2, pole term included, on smooth odd windows.
-- The proof is `plans_2026-11-12/door_h3_level_two/`'s proof of `RH.DoorH3.oddBound_two` restated for a function instead of a
-- coefficient vector (its lemmas `coef_odd`, `int_h_cos_even`, `int_h_sin_odd`, `coef_odd_psi`, `coef_odd_zero`, `hasSum_phiV`,
-- `hasSum_coef`, `levy_ge`, `hasSum_pole`, `form_two_ge`, `low_modes` and the assembly of `oddBound_two`, with the vector's function
-- replaced by `G`), applied to that folder's general lemmas and certificate (`hasSum_convStar_self`, `cs_bound`, `gram`,
-- `cert_quad`, `omF_le`, `pF_le`, `c0_le`), and joined to the stationary form through the intake `ArchLevy`
-- (`arch_eq_archPair`, `two_poleMoment_sq`) and `OddPrimeTwo` (the even antiderivative of an odd window).
import Vendor.Whole.Nov12.Certificate
import Theorems.Thm_RH_LevelThree_Band_Wire_weilForm_nonneg_of_le_seven_halves
import Vendor.Nov08.ConnesQuadArchLevy
import Theorems.Thm_RH_ConnesVSQuad_levyW_hasSum
import Theorems.Thm_RH_ConnesVSQuad_continuous_autocorr
import Theorems.Thm_RH_ConnesVSQuad_summable_levyTerm
import Theorems.Thm_RH_ConnesVSQuad_integrableOn_levyIntegrand
import Theorems.Thm_RH_ConnesVSQuad_tsum_lintegral_levyIntegrand_ne_top
import Theorems.Thm_RH_ConnesVSQuad_integrableOn_levyW_mul
import Theorems.Thm_RH_ConnesVSQuad_levyEnergy_eq_integral
import Theorems.Thm_RH_ConnesVSQuad_levyEnergy_eq_split
import Theorems.Thm_RH_ConnesVSQuad_arch_eq_archPair
import Theorems.Thm_RH_ConnesVSQuad_convStar_add_neg_ofReal
import Theorems.Thm_RH_ConnesVSQuad_arch_eq_archPair_convStar
import Theorems.Thm_RH_ConnesVSQuad_hasCompactSupport_autocorr
import Theorems.Thm_RH_ConnesVSQuad_poleMoment_eq_exp_pos
import Theorems.Thm_RH_ConnesVSQuad_poleMoment_sq
import Theorems.Thm_RH_ConnesVSQuad_two_poleMoment_sq
import Theorems.Thm_RH_ConnesVSQuad_neg_two_primeComb
import Theorems.Thm_RH_ConnesVSQuad_weilForm_eq_pairing
import Theorems.Thm_RH_ConnesVSQuad_weilForm_eq_pairing_convStar
import Definitions.Def_U63_ConnesQuadProp41
import Vendor.Nov08.ConnesQuadProp41
import Theorems.Thm_RH_ConnesVSQuad_star_mul_exp
import Theorems.Thm_RH_ConnesVSQuad_integrand_pos
import Theorems.Thm_RH_ConnesVSQuad_integrand_neg
import Theorems.Thm_RH_ConnesVSQuad_convStar_Ub_pos
import Theorems.Thm_RH_ConnesVSQuad_convStar_Ub_neg
import Theorems.Thm_RH_ConnesVSQuad_convStar_neg
import Theorems.Thm_RH_ConnesVSQuad_convStar_Ub_off
import Theorems.Thm_RH_ConnesVSQuad_convStar_Ub_diag
import Theorems.Thm_RH_ConnesVSQuad_exp_arg
import Theorems.Thm_RH_ConnesVSQuad_qPt_off
import Theorems.Thm_RH_ConnesVSQuad_qPt_diag
import Theorems.Thm_RH_ConnesVSQuad_qPt_re
import Theorems.Thm_RH_ConnesVSQuad_psiDirac_int
import Theorems.Thm_RH_ConnesVSQuad_hasDerivAt_psiDirac
import Theorems.Thm_RH_ConnesVSQuad_deriv_psiDirac_int
import Theorems.Thm_RH_ConnesVSQuad_psiDirac_neg
import Theorems.Thm_RH_ConnesVSQuad_deriv_psiDirac_neg
import Theorems.Thm_RH_ConnesVSQuad_qPt_off_psi
import Theorems.Thm_RH_ConnesVSQuad_qPt_diag_psi
import Theorems.Thm_RH_ConnesVSQuad_qPt_zero
import Theorems.Thm_RH_ConnesVSQuad_specialQ_add
import Theorems.Thm_RH_ConnesVSQuad_deriv_psiDiracComb
import Theorems.Thm_RH_ConnesVSQuad_specialQ_dirac
import Theorems.Thm_RH_ConnesVSQuad_psiDensity_eq
import Theorems.Thm_RH_ConnesVSQuad_continuous_psiDirac_left
import Theorems.Thm_RH_ConnesVSQuad_intervalIntegrable_psiDirac_mul
import Theorems.Thm_RH_ConnesVSQuad_hasDerivAt_psiDensity
import Theorems.Thm_RH_ConnesVSQuad_specialQ_density
import Theorems.Thm_RH_ConnesVSQuad_specialQ_continuousOn
import Theorems.Thm_RH_ConnesVSQuad_specialQ_pole
import Theorems.Thm_RH_ConnesVSQuad_specialQ_primeComb
import Theorems.Thm_RH_ConnesVSQuad_specialQ_pole_primeComb
import Theorems.Thm_RH_ConnesVSQuad_specialQ_smul
import Theorems.Thm_RH_ConnesVSQuad_specialQ_congr
import Theorems.Thm_RH_ConnesVSQuad_specialQ_delta
import Theorems.Thm_RH_ConnesVSQuad_aestronglyMeasurable_of_mul
import Theorems.Thm_RH_ConnesVSQuad_abs_psiDirac_sub_le
import Theorems.Thm_RH_ConnesVSQuad_abs_derivPsi_sub_le
import Theorems.Thm_RH_ConnesVSQuad_intervalIntegrable_FP
import Theorems.Thm_RH_ConnesVSQuad_hasDerivAt_psiFP
import Theorems.Thm_RH_ConnesVSQuad_specialQ_FP
import Theorems.Thm_RH_ConnesVSQuad_abs_mul_levyW_le
import Theorems.Thm_RH_ConnesVSQuad_intervalIntegrable_mul_levyW
import Theorems.Thm_RH_ConnesVSQuad_specialQ_arch
import Theorems.Thm_RH_ConnesVSQuad_specialQ_weilKernel
import Theorems.Thm_RH_ConnesVSQuad_dotProduct_trunc
import Theorems.Thm_RH_ConnesVSQuad_qForm_add
import Theorems.Thm_RH_ConnesVSQuad_phiV_zero
import Theorems.Thm_RH_ConnesVSQuad_integrable_Ub_pos
import Theorems.Thm_RH_ConnesVSQuad_integrable_Ub_neg
import Theorems.Thm_RH_ConnesVSQuad_star_fV_mul
import Theorems.Thm_RH_ConnesVSQuad_convStar_fV
import Theorems.Thm_RH_ConnesVSQuad_phiV_eq
import Theorems.Thm_RH_ConnesVSQuad_norm_convStar_le
import Theorems.Thm_RH_ConnesVSQuad_convStar_self_zero
import Theorems.Thm_RH_ConnesVSQuad_integrable_normSq_fV
import Theorems.Thm_RH_ConnesVSQuad_abs_phiV_le
import Theorems.Thm_RH_ConnesVSQuad_qPt_re_kC
import Theorems.Thm_RH_ConnesVSQuad_continuous_kC
import Theorems.Thm_RH_ConnesVSQuad_intervalIntegrable_fun_sum
import Theorems.Thm_RH_ConnesVSQuad_integral_sum_sum
import Theorems.Thm_RH_ConnesVSQuad_intervalIntegrable_density_qPt
import Theorems.Thm_RH_ConnesVSQuad_intervalIntegrable_FPd
import Theorems.Thm_RH_ConnesVSQuad_intervalIntegrable_FP_qPt
import Theorems.Thm_RH_ConnesVSQuad_qForm_qDirac
import Theorems.Thm_RH_ConnesVSQuad_qForm_qDensity
import Theorems.Thm_RH_ConnesVSQuad_qForm_qArch
import Theorems.Thm_RH_ConnesVSQuad_levyW_nonneg'
import Theorems.Thm_RH_ConnesVSQuad_archPair_phiV_ge
import Theorems.Thm_RH_ConnesVSQuad_integral_pole
import Theorems.Thm_RH_ConnesVSQuad_pole_phiV_ge
import Theorems.Thm_RH_ConnesVSQuad_primes_phiV_ge
import Theorems.Thm_RH_ConnesVSQuad_differentiableAt_psiArch
import Theorems.Thm_RH_ConnesVSQuad_differentiableAt_psiDiracComb
import Theorems.Thm_RH_ConnesVSQuad_specialQ_qWeil
import Theorems.Thm_RH_ConnesVSQuad_qWeil_lower
import Theorems.Thm_RH_ConnesVSQuad_rayleigh_nonempty
import Theorems.Thm_RH_ConnesVSQuad_rayleigh_lower
import Theorems.Thm_RH_ConnesVSQuad_lamWeil_le_lamStar
import Theorems.Thm_RH_ConnesVSQuad_H1_weil
import Theorems.Thm_RH_ConnesVSQuad_theorem_6_1_weil
import Definitions.Def_U63_LevinsonStep
import Vendor.Nov13.LevinsonStep
import Theorems.Thm_RH_LevinsonStep_IsBump_continuous
import Theorems.Thm_RH_LevinsonStep_IsBump_hasCompactSupport
import Theorems.Thm_RH_LevinsonStep_IsBump_integrable_mul
import Theorems.Thm_RH_LevinsonStep_IsBump_shift
import Theorems.Thm_RH_LevinsonStep_IsBump_mono
import Theorems.Thm_RH_LevinsonStep_poleP_shift
import Theorems.Thm_RH_LevinsonStep_poleMoment_shift
import Theorems.Thm_RH_LevinsonStep_autocorr_shift
import Theorems.Thm_RH_LevinsonStep_cosTransform_shift
import Theorems.Thm_RH_LevinsonStep_sinTransform_shift
import Theorems.Thm_RH_LevinsonStep_weilS_shift
import Theorems.Thm_RH_LevinsonStep_poleP_of_even
import Theorems.Thm_RH_LevinsonStep_sinTransform_of_even
import Theorems.Thm_RH_LevinsonStep_combS_of_window
import Theorems.Thm_RH_LevinsonStep_weilS_eq_weilForm
import Theorems.Thm_RH_LevinsonStep_cut_contDiff
import Theorems.Thm_RH_LevinsonStep_cut_eq_zero
import Theorems.Thm_RH_LevinsonStep_cut_eq_one
import Theorems.Thm_RH_LevinsonStep_IsBump_cut_left
import Theorems.Thm_RH_LevinsonStep_IsBump_cut_right
import Theorems.Thm_RH_LevinsonStep_nonneg_add_of_cross
import Theorems.Thm_RH_LevinsonStep_StatPos_mono
import Theorems.Thm_RH_LevinsonStep_statPos_of_cross
import Theorems.Thm_RH_LevinsonStep_IsBump_add
import Theorems.Thm_RH_LevinsonStep_IsBump_const_mul
import Theorems.Thm_RH_LevinsonStep_integral_lin
import Theorems.Thm_RH_LevinsonStep_cosTransform_lin
import Theorems.Thm_RH_LevinsonStep_sinTransform_lin
import Theorems.Thm_RH_LevinsonStep_poleP_lin
import Theorems.Thm_RH_LevinsonStep_poleMoment_lin
import Theorems.Thm_RH_LevinsonStep_IsBump_ev_window
import Theorems.Thm_RH_LevinsonStep_IsBump_od_window
import Theorems.Thm_RH_LevinsonStep_cosTransform_ev
import Theorems.Thm_RH_LevinsonStep_sinTransform_od
import Theorems.Thm_RH_LevinsonStep_IsBump_arch_integrable
import Theorems.Thm_RH_LevinsonStep_IsBump_autocorr_far
import Theorems.Thm_RH_LevinsonStep_IsBump_combS_eq_sum
import Theorems.Thm_RH_LevinsonStep_autocorr_quad
import Theorems.Thm_RH_LevinsonStep_weilS_quad
import Theorems.Thm_RH_LevinsonStep_weilS_add_smul
import Theorems.Thm_RH_LevinsonStep_cross_of_statPos
import Theorems.Thm_RH_LevinsonStep_statPos_iff_cross
import Theorems.Thm_RH_LevinsonStep_weilS_neg
import Theorems.Thm_RH_LevinsonStep_IsBump_ev
import Theorems.Thm_RH_LevinsonStep_IsBump_od
import Theorems.Thm_RH_LevinsonStep_weilS_sector
import Theorems.Thm_RH_LevinsonStep_statPos_of_sectors
import Theorems.Thm_RH_LevinsonStep_cosTransform_of_odd
import Theorems.Thm_RH_LevinsonStep_integral_deriv_mul_exp
import Theorems.Thm_RH_LevinsonStep_poleMoment_eq
import Theorems.Thm_RH_LevinsonStep_poleP_eq
import Theorems.Thm_RH_LevinsonStep_poleMoment_deriv_window
import Theorems.Thm_RH_LevinsonStep_poleP_deriv_window
import Theorems.Thm_RH_LevinsonStep_poleMoment_deriv2_window
import Theorems.Thm_RH_LevinsonStep_stability_of_statPos
import Theorems.Thm_RH_LevinsonStep_statPos_log_nat
import Theorems.Thm_RH_LevinsonStep_statPos_all
import Theorems.Thm_RH_LevinsonStep_riemannHypothesis_of_cross
import Definitions.Def_U63_OddPrimeTwo
import Vendor.Nov12.OddPrimeTwo
import Theorems.Thm_RH_OddPrimeTwo_IsOddWindow_continuous
import Theorems.Thm_RH_OddPrimeTwo_IsOddWindow_zero_of_le
import Theorems.Thm_RH_OddPrimeTwo_hasDerivAt_anti
import Theorems.Thm_RH_OddPrimeTwo_deriv_anti
import Theorems.Thm_RH_OddPrimeTwo_contDiff_anti
import Theorems.Thm_RH_OddPrimeTwo_integral_symm_odd
import Theorems.Thm_RH_OddPrimeTwo_anti_even
import Theorems.Thm_RH_OddPrimeTwo_anti_support
import Theorems.Thm_RH_OddPrimeTwo_isWindow_anti
import Theorems.Thm_RH_OddPrimeTwo_deriv_zero_of_support
import Theorems.Thm_RH_OddPrimeTwo_isWindow_deriv2
import Theorems.Thm_RH_OddPrimeTwo_cosTransform_deriv2
import Theorems.Thm_RH_OddPrimeTwo_tau_sq_mul_sq
import Theorems.Thm_RH_OddPrimeTwo_window_compact_deriv
import Theorems.Thm_RH_OddPrimeTwo_window_hasDerivAt
import Theorems.Thm_RH_OddPrimeTwo_window_hasDerivAt_deriv
import Theorems.Thm_RH_OddPrimeTwo_window_continuous_deriv
import Theorems.Thm_RH_OddPrimeTwo_byparts_one
import Theorems.Thm_RH_OddPrimeTwo_byparts_two
import Theorems.Thm_RH_OddPrimeTwo_autocorr_polar
import Theorems.Thm_RH_OddPrimeTwo_autocorr_deriv_far
import Theorems.Thm_RH_OddPrimeTwo_autocorr_deriv_spectral
import Theorems.Thm_RH_OddPrimeTwo_sinTransform_deriv
import Theorems.Thm_RH_OddPrimeTwo_integrableOn_tau_sq
import Theorems.Thm_RH_OddPrimeTwo_integrableOn_sq_one
import Theorems.Thm_RH_OddPrimeTwo_integral_deriv_sq
import Theorems.Thm_RH_OddPrimeTwo_primeComb_eleven_fifths
import Theorems.Thm_RH_OddPrimeTwo_oddFormM_ge_of_certificate

set_option autoImplicit false
noncomputable section

namespace RH.OddSectorTwo

open MeasureTheory Complex RH.ConnesVS RH.ConnesVSQuad RH.DoorH3 RH.Thesis
open scoped ComplexConjugate

/-! ### The Fourier coefficients of a real function on `[0, L]`, period `2L` -/

/-- The complex function `i·G`. -/
def fC (G : ℝ → ℝ) (x : ℝ) : ℂ := (G x : ℂ) * Complex.I

/-- `‖f̂_k‖²` for `f = i·G`, `f̂_k` its Fourier coefficients on `(0, 2L]`. -/
def coefG (L : ℝ) (G : ℝ → ℝ) (k : ℤ) : ℝ :=
  if h : 0 < L then ‖fourierCoeffOn (by linarith : (0:ℝ) < 2 * L) (fC G) k‖ ^ 2 else 0

lemma coefG_nonneg (L : ℝ) (G : ℝ → ℝ) (k : ℤ) : 0 ≤ coefG L G k := by
  unfold coefG; split_ifs <;> positivity

section Coef

variable {L : ℝ} {G : ℝ → ℝ}

lemma fC_supp (hGs : ∀ x, x ∉ Set.Icc 0 L → G x = 0) : ∀ x, x ∉ Set.Icc 0 L → fC G x = 0 := by
  intro x hx; simp [fC, hGs x hx]

lemma convStar_fC (G : ℝ → ℝ) (y : ℝ) : convStar (fC G) (fC G) y = ((autocorr G y : ℝ) : ℂ) := by
  unfold convStar fC autocorr
  have h := integral_sub_right_eq_self (μ := volume) (fun w => G w * G (w + y)) y
  simp only [sub_add_cancel] at h
  rw [← h]
  have e : (fun x => star ((G (x - y) : ℂ) * Complex.I) * ((G x : ℂ) * Complex.I))
      = fun x => ((G (x - y) * G x : ℝ) : ℂ) := by
    funext x
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [e]
  exact integral_ofReal

/-- `2 A_G(y) = Σ_k 4L ‖f̂_k‖² cos(πky/L)` on `[0, L]`. -/
theorem hasSum_Phi {y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) (hGc : Continuous G)
    (hGs : ∀ x, x ∉ Set.Icc 0 L → G x = 0) :
    HasSum (fun k : ℤ => 4 * L * coefG L G k * Real.cos (Real.pi * k * y / L)) (2 * autocorr G y) := by
  have hcs : HasCompactSupport G := HasCompactSupport.intro isCompact_Icc hGs
  obtain ⟨C, hC⟩ := hGc.bounded_above_of_compact_support hcs
  have hm : AEStronglyMeasurable (fC G) volume :=
    (by unfold fC; fun_prop : Continuous (fC G)).aestronglyMeasurable
  have hb : ∀ x, ‖fC G x‖ ≤ C := fun x => by simpa [fC] using hC x
  have H := hasSum_convStar_self hL hy0 hyL hm hb (fC_supp hGs)
  have Hre := (H.mul_left (2 * L : ℂ)).mapL Complex.reCLM
  have hval : Complex.reCLM ((2 * L : ℂ) * (((2 * L)⁻¹ : ℝ) * convStar (fC G) (fC G) y)) = autocorr G y := by
    have : (2 * L : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (2 * L : ℝ) ≠ 0)
    rw [← mul_assoc]
    push_cast
    rw [mul_inv_cancel₀ this, one_mul, convStar_fC]
    rfl
  rw [hval] at Hre
  refine hasSum_of_eq (fun k => ?_) rfl (Hre.mul_left 2)
  simp only [Complex.reCLM_apply, coefG, dif_pos hL]
  have harg : 2 * Real.pi * Complex.I * k * y / (2 * L) = ((Real.pi * k * y / L : ℝ) : ℂ) * Complex.I := by
    push_cast; field_simp
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- Parseval: `Σ_k ‖f̂_k‖² = ∫ G² / (2L)`. -/
theorem hasSum_coefG (hL : 0 < L) (hGc : Continuous G) (hGs : ∀ x, x ∉ Set.Icc 0 L → G x = 0) :
    HasSum (coefG L G) ((∫ w, G w ^ 2) / (2 * L)) := by
  have H := hasSum_Phi hL le_rfl hL.le hGc hGs
  simp only [mul_zero, zero_div, Real.cos_zero, mul_one] at H
  have h0 : autocorr G 0 = ∫ w, G w ^ 2 := by
    unfold autocorr; congr 1; funext w; rw [add_zero]; ring
  rw [h0] at H
  refine hasSum_of_eq (fun k => ?_) ?_ (H.mul_left (1 / (4 * L)))
  · field_simp
  · field_simp; ring

/-- `‖f̂_k‖² = ((∫₀ᴸ G sin(πk·/L))² + (∫₀ᴸ G cos(πk·/L))²)/(4L²)`. -/
lemma coefG_odd (hL : 0 < L) (hGc : Continuous G) (hGs : ∀ x, x ∉ Set.Icc 0 L → G x = 0) (k : ℤ) :
    coefG L G k = ((∫ x in (0:ℝ)..L, G x * Real.sin (Real.pi * k * x / L)) ^ 2
      + (∫ x in (0:ℝ)..L, G x * Real.cos (Real.pi * k * x / L)) ^ 2) / (4 * L ^ 2) := by
  unfold coefG
  rw [dif_pos hL, fourierCoeffOn_eq_integral]
  simp only [sub_zero, fourier_coe_apply, smul_eq_mul]
  set F : ℝ → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (x : ℂ) / ((2 * L : ℝ) : ℂ))
    * fC G x with hF
  have hFs : ∀ x, x ∉ Set.Icc 0 L → F x = 0 := fun x hx => by simp [hF, fC_supp hGs x hx]
  have h1 : ∫ x in (0:ℝ)..2 * L, F x = ∫ x in (0:ℝ)..L, F x := by
    rw [intervalIntegral_eq_integral_of_supp hFs le_rfl (by linarith) hL.le,
      intervalIntegral_eq_integral_of_supp hFs le_rfl le_rfl hL.le]
  have hpt : ∀ x, F x = ((G x * Real.sin (Real.pi * k * x / L) : ℝ) : ℂ)
      + ((G x * Real.cos (Real.pi * k * x / L) : ℝ) : ℂ) * Complex.I := by
    intro x
    simp only [hF, fC]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((-k : ℤ) : ℂ) * (x : ℂ) / ((2 * L : ℝ) : ℂ)
        = ((-(Real.pi * k * x / L) : ℝ) : ℂ) * Complex.I := by
      have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      push_cast; field_simp
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hA : IntervalIntegrable (fun x => G x * Real.sin (Real.pi * k * x / L)) volume 0 L :=
    (hGc.mul (by fun_prop)).intervalIntegrable _ _
  have hB : IntervalIntegrable (fun x => G x * Real.cos (Real.pi * k * x / L)) volume 0 L :=
    (hGc.mul (by fun_prop)).intervalIntegrable _ _
  have h2 : ∫ x in (0:ℝ)..L, F x = ((∫ x in (0:ℝ)..L, G x * Real.sin (Real.pi * k * x / L) : ℝ) : ℂ)
      + ((∫ x in (0:ℝ)..L, G x * Real.cos (Real.pi * k * x / L) : ℝ) : ℂ) * Complex.I := by
    simp_rw [hpt]
    rw [intervalIntegral.integral_add hA.ofReal' (hB.ofReal'.mul_const _),
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  rw [h1, h2, Complex.real_smul, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
    Complex.sq_norm, Complex.normSq_add_mul_I]
  field_simp
  ring

/-- For `G` odd about `L/2` the cosine integrals vanish at even `k`. -/
lemma int_cos_even (hGr : ∀ x, G (L - x) = -G x) {k : ℤ} (hk : Even k) (hL : 0 < L) :
    ∫ x in (0:ℝ)..L, G x * Real.cos (Real.pi * k * x / L) = 0 := by
  have h := intervalIntegral.integral_comp_sub_left (fun x => G x * Real.cos (Real.pi * k * x / L))
    (a := 0) (b := L) L
  simp only [sub_self, sub_zero] at h
  have hpt : ∀ x, G (L - x) * Real.cos (Real.pi * k * (L - x) / L)
      = -(G x * Real.cos (Real.pi * k * x / L)) := by
    intro x
    rw [hGr]
    have : Real.pi * k * (L - x) / L = k * Real.pi - Real.pi * k * x / L := by field_simp
    rw [this, Real.cos_sub, Real.cos_int_mul_pi, Real.sin_int_mul_pi, hk.neg_one_zpow]
    ring
  simp_rw [hpt, intervalIntegral.integral_neg] at h
  linarith

/-- For `G` odd about `L/2` the sine integrals vanish at odd `k`. -/
lemma int_sin_odd (hGr : ∀ x, G (L - x) = -G x) {k : ℤ} (hk : Odd k) (hL : 0 < L) :
    ∫ x in (0:ℝ)..L, G x * Real.sin (Real.pi * k * x / L) = 0 := by
  have h := intervalIntegral.integral_comp_sub_left (fun x => G x * Real.sin (Real.pi * k * x / L))
    (a := 0) (b := L) L
  simp only [sub_self, sub_zero] at h
  have hpt : ∀ x, G (L - x) * Real.sin (Real.pi * k * (L - x) / L)
      = -(G x * Real.sin (Real.pi * k * x / L)) := by
    intro x
    rw [hGr]
    have : Real.pi * k * (L - x) / L = k * Real.pi - Real.pi * k * x / L := by field_simp
    rw [this, Real.sin_sub, Real.cos_int_mul_pi, Real.sin_int_mul_pi, hk.neg_one_zpow]
    ring
  simp_rw [hpt, intervalIntegral.integral_neg] at h
  linarith

/-- `‖f̂_{±k}‖² = (∫₀ᴸ G ψ_k)²/(4L²)` for `G` odd about `L/2`. -/
lemma coefG_psi (hL : 0 < L) (hGc : Continuous G) (hGs : ∀ x, x ∉ Set.Icc 0 L → G x = 0)
    (hGr : ∀ x, G (L - x) = -G x) (k : ℕ) :
    coefG L G k = (∫ x in (0:ℝ)..L, G x * psi L k x) ^ 2 / (4 * L ^ 2) ∧
    coefG L G (-k) = (∫ x in (0:ℝ)..L, G x * psi L k x) ^ 2 / (4 * L ^ 2) := by
  have hcos_neg : ∀ x, Real.cos (Real.pi * ((-k : ℤ) : ℝ) * x / L) = Real.cos (Real.pi * (k : ℝ) * x / L) := by
    intro x; push_cast; rw [show Real.pi * -(k : ℝ) * x / L = -(Real.pi * k * x / L) by ring, Real.cos_neg]
  have hsin_neg : ∀ x, Real.sin (Real.pi * ((-k : ℤ) : ℝ) * x / L) = -Real.sin (Real.pi * (k : ℝ) * x / L) := by
    intro x; push_cast; rw [show Real.pi * -(k : ℝ) * x / L = -(Real.pi * k * x / L) by ring, Real.sin_neg]
  have hneg : coefG L G (-k) = coefG L G k := by
    rw [coefG_odd hL hGc hGs, coefG_odd hL hGc hGs]
    have e1 : ∫ x in (0:ℝ)..L, G x * Real.sin (Real.pi * ((-k : ℤ) : ℝ) * x / L)
        = -∫ x in (0:ℝ)..L, G x * Real.sin (Real.pi * ((k : ℤ) : ℝ) * x / L) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [hsin_neg]; push_cast; ring
    have e2 : ∫ x in (0:ℝ)..L, G x * Real.cos (Real.pi * ((-k : ℤ) : ℝ) * x / L)
        = ∫ x in (0:ℝ)..L, G x * Real.cos (Real.pi * ((k : ℤ) : ℝ) * x / L) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [hcos_neg]; push_cast; ring
    rw [e1, e2]
    ring
  rw [hneg]
  refine ⟨?_, ?_⟩ <;>
  · rw [coefG_odd hL hGc hGs]
    simp only [Int.cast_natCast]
    unfold psi
    rcases Nat.even_or_odd k with he | ho
    · have h2 : k % 2 = 0 := Nat.even_iff.mp he
      simp only [h2, zero_ne_one, if_false]
      have := int_cos_even hGr (k := k) (by exact_mod_cast he) hL
      simp only [Int.cast_natCast] at this
      rw [this]; ring
    · have h2 : k % 2 = 1 := Nat.odd_iff.mp ho
      simp only [h2, if_true]
      have := int_sin_odd hGr (k := k) (by exact_mod_cast ho) hL
      simp only [Int.cast_natCast] at this
      rw [this]; ring

/-- `‖f̂_0‖² = 0` for `G` odd about `L/2`. -/
lemma coefG_zero (hL : 0 < L) (hGc : Continuous G) (hGs : ∀ x, x ∉ Set.Icc 0 L → G x = 0)
    (hGr : ∀ x, G (L - x) = -G x) : coefG L G 0 = 0 := by
  rw [coefG_odd hL hGc hGs]
  have := int_cos_even hGr (k := 0) ⟨0, by norm_num⟩ hL
  simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Real.sin_zero, Real.cos_zero, mul_one,
    intervalIntegral.integral_zero] at this ⊢
  rw [this]; ring

end Coef

/-! ### The diagonal lower bound, for a cosine series with nonnegative coefficients -/

section Diagonal

variable {L : ℝ} {c : ℤ → ℝ} {Φ : ℝ → ℝ}

lemma summable_c_mul (hc0 : ∀ k, 0 ≤ c k) (hcs : Summable c) {g : ℤ → ℝ} {B : ℝ} (hg : ∀ k, |g k| ≤ B) :
    Summable fun k => c k * g k := by
  refine Summable.of_norm_bounded (hcs.mul_right B) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc0 k)]
  exact mul_le_mul_of_nonneg_left (hg k) (hc0 k)

lemma hasSum_Phi_sub {y : ℝ} (hL : 0 < L)
    (hΦ : ∀ y, 0 ≤ y → y ≤ L → HasSum (fun k : ℤ => 4 * L * c k * Real.cos (Real.pi * k * y / L)) (Φ y)) (hy0 : 0 ≤ y) (hyL : y ≤ L) :
    HasSum (fun k : ℤ => 4 * L * c k * (1 - Real.cos (Real.pi * k * y / L))) (Φ 0 - Φ y) := by
  refine hasSum_of_eq (fun k => ?_) rfl ((hΦ 0 le_rfl hL.le).sub (hΦ y hy0 hyL))
  simp only [mul_zero, zero_div, Real.cos_zero]
  ring

/-- The Lévy energy is at least the diagonal one. -/
theorem levy_ge' (hL : 0 < L) (hc0 : ∀ k, 0 ≤ c k) (hcs : Summable c)
    (hΦ : ∀ y, 0 ≤ y → y ≤ L → HasSum (fun k : ℤ => 4 * L * c k * Real.cos (Real.pi * k * y / L)) (Φ y))
    (hLint : IntervalIntegrable (fun y => levyW y * (Φ 0 - Φ y)) volume 0 L) (ω : ℤ → ℝ) {B : ℝ}
    (hB : ∀ k, |ω k| ≤ B) (hω : ∀ k, ω k ≤ levyCos L k) :
    ∑' k, 4 * L * c k * ω k ≤ ∫ y in (0:ℝ)..L, levyW y * (Φ 0 - Φ y) := by
  have hs : Summable fun k => 4 * L * c k * ω k := by
    have := (summable_c_mul hc0 hcs hB).mul_left (4 * L)
    refine this.congr fun k => ?_
    ring
  refine hs.tsum_le_of_sum_le fun S => ?_
  have hint : ∀ k : ℤ, IntervalIntegrable (fun y => levyW y * (1 - Real.cos (Real.pi * k * y / L))) volume 0 L := by
    intro k
    have := intervalIntegrable_levyW_one_sub_cos hL (Real.pi * k / L)
    refine this.congr fun y _ => ?_
    rw [div_mul_eq_mul_div]
  calc ∑ k ∈ S, 4 * L * c k * ω k
      ≤ ∑ k ∈ S, 4 * L * c k * levyCos L k := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul_of_nonneg_left (hω k) (by have := hc0 k; positivity)
    _ = ∑ k ∈ S, ∫ y in (0:ℝ)..L, 4 * L * c k * (levyW y * (1 - Real.cos (Real.pi * k * y / L))) := by
        simp only [levyCos, intervalIntegral.integral_const_mul]
    _ = ∫ y in (0:ℝ)..L, ∑ k ∈ S, 4 * L * c k * (levyW y * (1 - Real.cos (Real.pi * k * y / L))) :=
        (intervalIntegral.integral_finsetSum fun k _ => (hint k).const_mul _).symm
    _ = ∫ y in (0:ℝ)..L, levyW y * ∑ k ∈ S, 4 * L * c k * (1 - Real.cos (Real.pi * k * y / L)) := by
        refine intervalIntegral.integral_congr fun y _ => ?_
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ ≤ ∫ y in (0:ℝ)..L, levyW y * (Φ 0 - Φ y) := by
        refine intervalIntegral.integral_mono_on hL.le ?_ hLint fun y hy => ?_
        · have : IntervalIntegrable (fun y => ∑ k ∈ S, 4 * L * c k *
              (levyW y * (1 - Real.cos (Real.pi * k * y / L)))) volume 0 L :=
            intervalIntegrable_fun_sum _ fun k _ => (hint k).const_mul _
          refine this.congr fun y _ => ?_
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        · refine mul_le_mul_of_nonneg_left ?_ (levyW_nonneg' hy.1)
          refine sum_le_hasSum S (fun k _ => ?_) (hasSum_Phi_sub hL hΦ hy.1 hy.2)
          have := hc0 k
          have := one_sub_cos_nonneg (Real.pi * k * y / L)
          positivity

/-- The pole part is diagonal. -/
theorem hasSum_pole' (hL : 0 < L) (hc0 : ∀ k, 0 ≤ c k) (hcs : Summable c)
    (hΦ : ∀ y, 0 ≤ y → y ≤ L → HasSum (fun k : ℤ => 4 * L * c k * Real.cos (Real.pi * k * y / L)) (Φ y)) :
    HasSum (fun k : ℤ => 4 * L * c k * poleCos L k) (∫ y in (0:ℝ)..L, 2 * Real.cosh (y / 2) * Φ y) := by
  have hsum := hcs
  have H := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := L)
    (F := fun (k : ℤ) y => 2 * Real.cosh (y / 2) * (4 * L * c k * Real.cos (Real.pi * k * y / L)))
    (f := fun y => 2 * Real.cosh (y / 2) * Φ y)
    (fun k _ => 2 * Real.cosh (L / 2) * (4 * L * c k))
    (fun k => (by fun_prop : Continuous fun y : ℝ =>
      2 * Real.cosh (y / 2) * (4 * L * c k * Real.cos (Real.pi * k * y / L))).aestronglyMeasurable)
    (fun k => by
      filter_upwards with y hy
      rw [Set.uIoc_of_le hL.le] at hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * Real.cosh (y / 2)), abs_mul,
        abs_of_nonneg (by have := hc0 k; positivity : (0:ℝ) ≤ 4 * L * c k)]
      have hc : |Real.cos (Real.pi * k * y / L)| ≤ 1 := Real.abs_cos_le_one _
      have hch : 2 * Real.cosh (y / 2) ≤ 2 * Real.cosh (L / 2) := by
        have : |y / 2| ≤ |L / 2| := by
          rw [abs_of_nonneg (by linarith [hy.1]), abs_of_nonneg (by linarith)]; linarith [hy.2]
        linarith [Real.cosh_le_cosh.mpr this]
      have h4 : 0 ≤ 4 * L * c k := by have := hc0 k; positivity
      calc 2 * Real.cosh (y / 2) * (4 * L * c k * |Real.cos (Real.pi * k * y / L)|)
          ≤ 2 * Real.cosh (L / 2) * (4 * L * c k * 1) := by gcongr
        _ = _ := by ring)
    (by
      filter_upwards with y _
      exact (hsum.mul_left (4 * L)).mul_left (2 * Real.cosh (L / 2)))
    intervalIntegrable_const
    (by
      filter_upwards with y hy
      rw [Set.uIoc_of_le hL.le] at hy
      exact (hΦ y hy.1.le hy.2).mul_left (2 * Real.cosh (y / 2)))
  refine hasSum_of_eq (fun k => ?_) rfl H
  unfold poleCos
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  ring

/-- **The pairing is bounded below by a diagonal form**: for `c₀ ≤ c_L` and bounded `ω_k ≤ W_k`, `π_k ≤ p_k`,
`4L Σ_k c_k (c₀ + ω_k/2 + π_k) ≤ archPair L Φ + ∫₀ᴸ 2cosh(y/2) Φ`. -/
theorem form_ge' (hL : 0 < L) (hc0 : ∀ k, 0 ≤ c k) (hcs : Summable c)
    (hΦ : ∀ y, 0 ≤ y → y ≤ L → HasSum (fun k : ℤ => 4 * L * c k * Real.cos (Real.pi * k * y / L)) (Φ y))
    (hLint : IntervalIntegrable (fun y => levyW y * (Φ 0 - Φ y)) volume 0 L) (c₀ : ℝ) (hc : c₀ ≤ cArch L)
    (ω π : ℤ → ℝ) {B : ℝ} (hωB : ∀ k, |ω k| ≤ B) (hπB : ∀ k, |π k| ≤ B) (hω : ∀ k, ω k ≤ levyCos L k)
    (hπ : ∀ k, π k ≤ poleCos L k) :
    4 * L * ∑' k, c k * (c₀ + ω k / 2 + π k) ≤ archPair L Φ + ∫ y in (0:ℝ)..L, 2 * Real.cosh (y / 2) * Φ y := by
  have hsum := hcs
  have h0 : HasSum (fun k => 4 * L * c k) (Φ 0) := by
    refine hasSum_of_eq (fun k => ?_) rfl (hΦ 0 le_rfl hL.le)
    simp
  have hΦ0 : 0 ≤ Φ 0 := h0.nonneg fun k => by have := hc0 k; positivity
  have hE := levy_ge' hL hc0 hcs hΦ hLint ω hωB hω
  have hP := hasSum_pole' hL hc0 hcs hΦ
  have hPle : ∑' k, 4 * L * c k * π k ≤ ∫ y in (0:ℝ)..L, 2 * Real.cosh (y / 2) * Φ y := by
    rw [← hP.tsum_eq]
    refine Summable.tsum_le_tsum (fun k => ?_) ?_ hP.summable
    · exact mul_le_mul_of_nonneg_left (hπ k) (by have := hc0 k; positivity)
    · exact ((summable_c_mul hc0 hcs hπB).mul_left (4 * L)).congr fun k => by ring
  have hA : archPair L (Φ) = cArch L * Φ 0 +
      (1 / 2) * ∫ y in (0:ℝ)..L, levyW y * (Φ 0 - Φ y) := by
    unfold archPair cArch; ring
  have hsω : Summable fun k => 4 * L * c k * ω k :=
    ((summable_c_mul hc0 hcs hωB).mul_left (4 * L)).congr fun k => by ring
  have hsπ : Summable fun k => 4 * L * c k * π k :=
    ((summable_c_mul hc0 hcs hπB).mul_left (4 * L)).congr fun k => by ring
  have hs0 : Summable fun k => 4 * L * c k * c₀ := (hsum.mul_left (4 * L)).mul_right c₀
  have hexp : 4 * L * ∑' k, c k * (c₀ + ω k / 2 + π k)
      = c₀ * Φ 0 + (1 / 2) * ∑' k, 4 * L * c k * ω k + ∑' k, 4 * L * c k * π k := by
    rw [← tsum_mul_left]
    have e1 : (fun k => 4 * L * (c k * (c₀ + ω k / 2 + π k)))
        = fun k => (4 * L * c k * c₀ + (1 / 2) * (4 * L * c k * ω k)) + 4 * L * c k * π k := by
      funext k; ring
    rw [e1, Summable.tsum_add (hs0.add (hsω.mul_left _)) hsπ, Summable.tsum_add hs0 (hsω.mul_left _),
      tsum_mul_left, tsum_mul_right, h0.tsum_eq]
    ring
  rw [hexp, hA]
  have := mul_le_mul_of_nonneg_right hc hΦ0
  linarith

end Diagonal

/-! ### The odd sector of the diagonal form at `L = log 2` -/

section Assembly

variable {G : ℝ → ℝ}

lemma integral_supp_sq {L : ℝ} (hL : 0 ≤ L) (hGs : ∀ x, x ∉ Set.Icc 0 L → G x = 0) :
    ∫ x in (0:ℝ)..L, G x ^ 2 = ∫ w, G w ^ 2 := by
  rw [intervalIntegral.integral_of_le hL, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hGs x hx]; ring

/-- The low-mode bound for a continuous function: `Σ_{k=1}^{6} m_k (∫₀ᴸ G ψ_k)² ≤ L λ' ∫₀ᴸ G²`, `λ' = 1947/2500`. -/
lemma low_modes' (hGc : Continuous G) :
    ∑ j ∈ Finset.range 6, mTab (j + 1) * (∫ x in (0:ℝ)..Real.log 2, G x * psi (Real.log 2) (j + 1) x) ^ 2
      ≤ (Real.log 2 * (1947 / 2500)) * ∫ x in (0:ℝ)..Real.log 2, G x ^ 2 := by
  set L := Real.log 2 with hLdef
  have hL : 0 < L := Real.log_pos one_lt_two
  refine cs_bound (L := L) (n := 6) G (fun j => psi L (j + 1)) (fun j => mTab (j + 1)) _ (by positivity)
    (fun k hk => ?_) ?_ (fun k => (hGc.mul (psi_continuous L (k + 1))).intervalIntegrable _ _)
    (fun j k => ((psi_continuous L (j + 1)).mul (psi_continuous L (k + 1))).intervalIntegrable _ _) ?_ hL.le
  · simp only [Finset.mem_range] at hk
    interval_cases k <;> norm_num [mTab]
  · exact (hGc.pow 2).intervalIntegrable _ _
  · intro b
    have hg : ∀ j k : ℕ, ∫ x in (0:ℝ)..L, psi L (j + 1) x * psi L (k + 1) x
        = L * ((if j + 1 = k + 1 then 1 / 2 else 0) + gB (j + 1) (k + 1) / Real.pi) :=
      fun j k => gram hL (by omega) (by omega)
    simp only [hg]
    have hπ0 := Real.pi_pos
    have ht0 : (1000000 / 3141593 : ℝ) ≤ Real.pi⁻¹ := by
      rw [show (1000000 / 3141593 : ℝ) = (3141593 / 1000000)⁻¹ by norm_num]
      exact inv_anti₀ hπ0 pi_lt'.le
    have ht1 : Real.pi⁻¹ ≤ (125000 / 392699 : ℝ) := by
      rw [show (125000 / 392699 : ℝ) = (3141592 / 1000000)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) pi_gt'.le
    have hc := cert_quad (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) Real.pi⁻¹ ht0 ht1
    unfold certF certG at hc
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, gB, mTab]
    norm_num
    have key := mul_nonneg hL.le hc
    ring_nf at key ⊢
    linarith

/-- **The odd sector of the diagonal form.** For continuous `G` supported in `[0, log 2]` and odd about its midpoint,
`(15267/312500) ∫ G² ≤ 4L Σ_k ‖f̂_k‖² (c₀ + ω_k/2 + π_k)` with the certified `c₀`, `ω`, `π` of `RH.DoorH3`. -/
theorem odd_diag_ge (hGc : Continuous G) (hGs : ∀ x, x ∉ Set.Icc 0 (Real.log 2) → G x = 0)
    (hGr : ∀ x, G (Real.log 2 - x) = -G x) :
    (15267 / 312500) * (∫ w, G w ^ 2)
      ≤ 4 * Real.log 2 * ∑' k, coefG (Real.log 2) G k * (-149257 / 125000 + omF k / 2 + pF k) := by
  set L := Real.log 2 with hLdef
  have hL : 0 < L := Real.log_pos one_lt_two
  set c := coefG L G with hc
  set S := ∫ w, G w ^ 2 with hS
  have hsum : HasSum c (S / (2 * L)) := hasSum_coefG hL hGc hGs
  set δt : ℝ := -149257 / 125000 + 3995269 / 1000000 / 2 + (-3513 / 10000000) with hδt
  set e : ℤ → ℝ := fun k => (-149257 / 125000 + omF k / 2 + pF k) - δt with he
  have he_supp : ∀ k ∉ Finset.Icc (-6 : ℤ) 6, c k * e k = 0 := by
    intro k hk
    have hk' : 7 ≤ k.natAbs := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hk
      omega
    have hk0 : k ≠ 0 := by omega
    simp only [he, hδt, omF, pF, if_neg hk0, omTab_ge7 hk', pTab_ge7 hk']
    push_cast; ring
  have hse : Summable fun k => c k * e k := by
    refine summable_of_ne_finset_zero (s := Finset.Icc (-6 : ℤ) 6) fun k hk => he_supp k hk
  have hsplit : ∑' k, c k * (-149257 / 125000 + omF k / 2 + pF k) = δt * (S / (2 * L)) + ∑' k, c k * e k := by
    rw [← hsum.tsum_eq, ← tsum_mul_left, ← Summable.tsum_add (hsum.summable.mul_left δt) hse]
    congr 1; funext k; simp only [he]; ring
  rw [hsplit, tsum_eq_sum (s := Finset.Icc (-6 : ℤ) 6) fun k hk => he_supp k hk]
  -- the coefficients through `ψ_k`
  set a : ℕ → ℝ := fun k => ∫ x in (0:ℝ)..L, G x * psi L k x with ha
  set X := ∑ j ∈ Finset.range 6, mTab (j + 1) * a (j + 1) ^ 2 with hXdef
  have hX : X ≤ L * (1947 / 2500) * S := by
    have h := low_modes' hGc
    rw [integral_supp_sq hL.le hGs] at h
    exact h
  have hc0 : c 0 = 0 := coefG_zero hL hGc hGs hGr
  have hcp := fun k : ℕ => (coefG_psi hL hGc hGs hGr k).1
  have hcn := fun k : ℕ => (coefG_psi hL hGc hGs hGr k).2
  have hfin : ∑ k ∈ Finset.Icc (-6 : ℤ) 6, c k * e k = -X / (2 * L ^ 2) := by
    have hIcc : Finset.Icc (-6 : ℤ) 6 = {-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6} := by decide
    rw [hIcc]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have hq : ∀ j : ℕ, c j = a j ^ 2 / (4 * L ^ 2) ∧ c (-j) = a j ^ 2 / (4 * L ^ 2) := fun j =>
      ⟨hcp j, hcn j⟩
    have h1 := (hq 1).1; have h2 := (hq 2).1; have h3 := (hq 3).1; have h4 := (hq 4).1; have h5 := (hq 5).1
    have h6 := (hq 6).1
    have n1 := (hq 1).2; have n2 := (hq 2).2; have n3 := (hq 3).2; have n4 := (hq 4).2; have n5 := (hq 5).2
    have n6 := (hq 6).2
    push_cast at h1 h2 h3 h4 h5 h6 n1 n2 n3 n4 n5 n6
    rw [hc0, h1, h2, h3, h4, h5, h6, n1, n2, n3, n4, n5, n6]
    simp only [hXdef, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, he, hδt, omF, pF, ha]
    norm_num [omTab, pTab, mTab]
    field_simp
    ring
  rw [hfin]
  have huu : 0 ≤ S := integral_nonneg fun w => sq_nonneg _
  have e1 : 4 * L * (δt * (S / (2 * L)) + -X / (2 * L ^ 2)) = 2 * δt * S - 2 * (X / L) := by
    field_simp; ring
  have e2 : X / L ≤ (1947 / 2500) * S := by
    rw [div_le_iff₀ hL]; linarith
  rw [e1, hδt]
  linarith

end Assembly

/-! ### Polarization: a pairing of `A_g` from the pairings of three even windows -/

section Polar

variable {L : ℝ} {A1 A2 A3 Ag : ℝ → ℝ}

lemma levy_int_polar (pol : ∀ t, A1 t + A2 t - A3 t = 2 * Ag t)
    (i1 : IntervalIntegrable (fun y => levyW y * (2 * A1 0 - 2 * A1 y)) volume 0 L)
    (i2 : IntervalIntegrable (fun y => levyW y * (2 * A2 0 - 2 * A2 y)) volume 0 L)
    (i3 : IntervalIntegrable (fun y => levyW y * (2 * A3 0 - 2 * A3 y)) volume 0 L) :
    IntervalIntegrable (fun y => levyW y * (2 * Ag 0 - 2 * Ag y)) volume 0 L := by
  have e : (fun y => levyW y * (2 * Ag 0 - 2 * Ag y)) = fun y => (1 / 2) * ((levyW y * (2 * A1 0 - 2 * A1 y)
      + levyW y * (2 * A2 0 - 2 * A2 y)) - levyW y * (2 * A3 0 - 2 * A3 y)) := by
    funext y
    have p0 := pol 0
    have py := pol y
    linear_combination (-levyW y) * p0 + (levyW y) * py
  rw [e]
  exact ((i1.add i2).sub i3).const_mul _

lemma archPair_polar (pol : ∀ t, A1 t + A2 t - A3 t = 2 * Ag t)
    (i1 : IntervalIntegrable (fun y => levyW y * (2 * A1 0 - 2 * A1 y)) volume 0 L)
    (i2 : IntervalIntegrable (fun y => levyW y * (2 * A2 0 - 2 * A2 y)) volume 0 L)
    (i3 : IntervalIntegrable (fun y => levyW y * (2 * A3 0 - 2 * A3 y)) volume 0 L) :
    archPair L (fun y => 2 * A1 y) + archPair L (fun y => 2 * A2 y) - archPair L (fun y => 2 * A3 y)
      = 2 * archPair L (fun y => 2 * Ag y) := by
  have hI : (∫ y in (0:ℝ)..L, levyW y * (2 * A1 0 - 2 * A1 y)) + (∫ y in (0:ℝ)..L, levyW y * (2 * A2 0 - 2 * A2 y))
      - (∫ y in (0:ℝ)..L, levyW y * (2 * A3 0 - 2 * A3 y))
      = 2 * ∫ y in (0:ℝ)..L, levyW y * (2 * Ag 0 - 2 * Ag y) := by
    have i12 : IntervalIntegrable (fun y => levyW y * (2 * A1 0 - 2 * A1 y) + levyW y * (2 * A2 0 - 2 * A2 y))
        volume 0 L := i1.add i2
    rw [← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_sub i12 i3,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have p0 := pol 0
    have py := pol y
    linear_combination (2 * levyW y) * p0 - (2 * levyW y) * py
  have p0 := pol 0
  simp only [archPair]
  linear_combination (RH.Thesis.archKernel 0 + ∫ u in Set.Ioi L, levyW u) * p0 + (1 / 2) * hI

lemma pole_polar (pol : ∀ t, A1 t + A2 t - A3 t = 2 * Ag t) (c1 : Continuous A1) (c2 : Continuous A2)
    (c3 : Continuous A3) :
    (∫ y in (0:ℝ)..L, 2 * Real.cosh (y / 2) * (2 * A1 y)) + (∫ y in (0:ℝ)..L, 2 * Real.cosh (y / 2) * (2 * A2 y))
      - (∫ y in (0:ℝ)..L, 2 * Real.cosh (y / 2) * (2 * A3 y))
      = 2 * ∫ y in (0:ℝ)..L, 2 * Real.cosh (y / 2) * (2 * Ag y) := by
  have hc : Continuous fun y : ℝ => 2 * Real.cosh (y / 2) := by fun_prop
  have i1 : IntervalIntegrable (fun y => 2 * Real.cosh (y / 2) * (2 * A1 y)) volume 0 L :=
    (hc.mul (continuous_const.mul c1)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun y => 2 * Real.cosh (y / 2) * (2 * A2 y)) volume 0 L :=
    (hc.mul (continuous_const.mul c2)).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun y => 2 * Real.cosh (y / 2) * (2 * A3 y)) volume 0 L :=
    (hc.mul (continuous_const.mul c3)).intervalIntegrable _ _
  have i12 : IntervalIntegrable (fun y => 2 * Real.cosh (y / 2) * (2 * A1 y) + 2 * Real.cosh (y / 2) * (2 * A2 y))
      volume 0 L := i1.add i2
  rw [← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_sub i12 i3,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  have py := pol y
  linear_combination (4 * Real.cosh (y / 2)) * py

end Polar

/-! ### The stationary form of an odd window at level 2 as the door's pairing -/

section OddWindow

open RH.OddPrimeTwo RH.LevinsonStep

variable {g : ℝ → ℝ}

lemma bump_right_zero {a b : ℝ} {u : ℝ → ℝ} (h : IsBump a b u) : u b = 0 := by
  have hcl : IsClosed {w | u w = 0} := isClosed_eq h.continuous continuous_const
  have hsub : Set.Ioi b ⊆ {w | u w = 0} := fun w hw => h.support w (Or.inr hw)
  have hc := hcl.closure_subset_iff.mpr hsub
  exact hc (by rw [closure_Ioi]; exact Set.self_mem_Ici)

lemma bump_autocorr_far_le {a b : ℝ} {u : ℝ → ℝ} (h : IsBump a b u) {s : ℝ} (hs : b - a ≤ s) :
    autocorr u s = 0 := by
  unfold autocorr
  have : (fun w => u w * u (w + s)) = fun _ => 0 := by
    funext w
    rcases lt_or_ge w a with hw | hw
    · rw [h.support w (Or.inl hw), zero_mul]
    · rcases eq_or_lt_of_le (show b ≤ w + s by linarith) with he | hl
      · rw [← he, bump_right_zero h, mul_zero]
      · rw [h.support (w + s) (Or.inr hl), mul_zero]
  rw [this, integral_zero]

lemma levy_int_window {f : ℝ → ℝ} (hf : IsWindow 2 f) :
    IntervalIntegrable (fun y => levyW y * (2 * autocorr f 0 - 2 * autocorr f y)) volume 0 (Real.log 2) := by
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 := (integrableOn_levyW_mul hf).mono_set (Set.Ioc_subset_Ioi_self : Set.Ioc 0 (Real.log 2) ⊆ Set.Ioi 0)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
  have e : (fun y => levyW y * (2 * autocorr f 0 - 2 * autocorr f y))
      = fun y => 2 * (levyW y * ((∫ w, f w ^ 2) - autocorr f y)) := by
    funext y; rw [autocorr_zero]; ring
  rw [e]
  exact h1.const_mul 2

/-- The autocorrelation of an odd window at level 2 from those of three even windows (`autocorr_polar`). -/
lemma polar_odd_two (hg : IsOddWindow 2 g) (t : ℝ) :
    autocorr (anti 2 g) t + autocorr (deriv (deriv (anti 2 g))) t
      - autocorr (fun w => anti 2 g w + deriv (deriv (anti 2 g)) w) t = 2 * autocorr g t := by
  have h := autocorr_polar (isWindow_anti hg) t
  rw [show autocorr (deriv (anti 2 g)) t = autocorr g t by rw [deriv_anti hg]] at h
  exact h

lemma levy_int_odd_two (hg : IsOddWindow 2 g) :
    IntervalIntegrable (fun y => levyW y * (2 * autocorr g 0 - 2 * autocorr g y)) volume 0 (Real.log 2) :=
  levy_int_polar (polar_odd_two hg) (levy_int_window (isWindow_anti hg))
    (levy_int_window (isWindow_deriv2 (isWindow_anti hg)))
    (levy_int_window (isWindow_add (isWindow_anti hg) (isWindow_deriv2 (isWindow_anti hg))))

/-- **The stationary form of an odd window at level 2 is the door's pairing of `2 A_g`**: the archimedean pairing on
`[0, log 2]` plus the pole density `2cosh(y/2)`; no prime is read. -/
theorem weilS_odd_two_eq (hg : IsOddWindow 2 g) :
    weilS g = archPair (Real.log 2) (fun y => 2 * autocorr g y)
      + ∫ y in (0:ℝ)..Real.log 2, 2 * Real.cosh (y / 2) * (2 * autocorr g y) := by
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hh : IsWindow 2 (anti 2 g) := isWindow_anti hg
  have hdg : deriv (anti 2 g) = g := deriv_anti hg
  have h2 := isWindow_deriv2 hh
  have hs := isWindow_add hh h2
  have pol := polar_odd_two hg
  -- the archimedean term
  have hA : (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), (cosTransform g τ ^ 2 + sinTransform g τ ^ 2) * archKernel τ)
      = archPair (Real.log 2) (fun y => 2 * autocorr g y) := by
    have j1 := RH.Bet.integrableOn_sq_arch hh
    have j2 := RH.Bet.integrableOn_sq_arch h2
    have j3 := RH.Bet.integrableOn_sq_arch hs
    have e : (fun τ => (cosTransform g τ ^ 2 + sinTransform g τ ^ 2) * archKernel τ)
        = fun τ => (1 / 2) * ((cosTransform (anti 2 g) τ ^ 2 * archKernel τ
            + cosTransform (deriv (deriv (anti 2 g))) τ ^ 2 * archKernel τ)
          - cosTransform (fun w => anti 2 g w + deriv (deriv (anti 2 g)) w) τ ^ 2 * archKernel τ) := by
      funext τ
      have hS : sinTransform g τ = -τ * cosTransform (anti 2 g) τ := by
        have := sinTransform_deriv hh τ
        rwa [hdg] at this
      rw [cosTransform_of_odd hg.odd, hS]
      have ht := tau_sq_mul_sq hh τ
      linear_combination (archKernel τ) * ht
    have j12 : IntegrableOn (fun τ => cosTransform (anti 2 g) τ ^ 2 * archKernel τ
        + cosTransform (deriv (deriv (anti 2 g))) τ ^ 2 * archKernel τ) (Set.Ioi 0) := j1.add j2
    rw [e, integral_const_mul, integral_sub j12 j3, integral_add j1 j2]
    have a1 := arch_eq_archPair one_lt_two hh
    have a2 := arch_eq_archPair one_lt_two h2
    have a3 := arch_eq_archPair one_lt_two hs
    have key := archPair_polar pol (levy_int_window hh) (levy_int_window h2) (levy_int_window hs)
    linear_combination (1 / 2) * a1 + (1 / 2) * a2 - (1 / 2) * a3 + (1 / 2) * key
  -- the pole term
  have hP : 2 * (poleP g * poleMoment g)
      = ∫ y in (0:ℝ)..Real.log 2, 2 * Real.cosh (y / 2) * (2 * autocorr g y) := by
    have p1 := two_poleMoment_sq one_lt_two hh
    have p2 := two_poleMoment_sq one_lt_two h2
    have p3 := two_poleMoment_sq one_lt_two hs
    have key := pole_polar (L := Real.log 2) pol (continuous_autocorr hh) (continuous_autocorr h2)
      (continuous_autocorr hs)
    have m2 := poleMoment_deriv2_window hh
    have m3 : poleMoment (fun w => anti 2 g w + deriv (deriv (anti 2 g)) w)
        = poleMoment (anti 2 g) + poleMoment (deriv (deriv (anti 2 g))) := by
      unfold poleMoment
      rw [← integral_add (window_integrable_mul hh (by fun_prop)) (window_integrable_mul h2 (by fun_prop))]
      congr 1; funext w; ring
    have q1 : poleP g = -(1 / 2) * poleMoment (anti 2 g) := by
      have := poleP_deriv_window hh
      rw [hdg] at this
      rw [this, poleP_of_even hh.even]
    have q2 : poleMoment g = (1 / 2) * poleMoment (anti 2 g) := by
      have := poleMoment_deriv_window hh
      rw [hdg] at this
      exact this
    rw [m3, m2] at p3
    rw [m2] at p2
    rw [q1, q2]
    linear_combination (1 / 2) * key + (1 / 2) * p1 + (1 / 2) * p2 - (1 / 2) * p3
  -- the comb
  have hb : IsBump (-(Real.log 2 / 2)) (Real.log 2 / 2) g :=
    ⟨hg.smooth, fun w hw => hg.support w (by
      rcases hw with hw | hw
      · exact lt_abs.mpr (Or.inr (by linarith))
      · exact lt_abs.mpr (Or.inl hw))⟩
  have hC : combS g = 0 := by
    have hN : Real.exp (Real.log 2 / 2 - -(Real.log 2 / 2)) < ((3 : ℕ) : ℝ) := by
      rw [show Real.log 2 / 2 - -(Real.log 2 / 2) = Real.log 2 by ring, Real.exp_log two_pos]; norm_num
    rw [hb.combS_eq_sum hN]
    have hz : autocorr g (Real.log 2) = 0 := bump_autocorr_far_le hb (by linarith)
    simp [Finset.sum_range_succ, hz]
  unfold weilS
  rw [hP, hA, hC]
  ring

/-- **The odd sector at level 2, pole term included.** `(15267/312500) ∫ g² ≤ weilS g` for every odd window `g` of level 2.
Proof path: the base of the Levinson door (`RH.LevinsonStep.OddPos 2`). -/
theorem oddSector_two_ge (hg : IsOddWindow 2 g) : (15267 / 312500) * (∫ w, g w ^ 2) ≤ weilS g := by
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hGc : Continuous (shift (Real.log 2 / 2) g) :=
    hg.smooth.continuous.comp (continuous_id.sub continuous_const)
  have hGs : ∀ x, x ∉ Set.Icc 0 (Real.log 2) → shift (Real.log 2 / 2) g x = 0 := by
    intro x hx
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    refine hg.support _ ?_
    rcases hx with hx | hx
    · exact lt_abs.mpr (Or.inr (by linarith))
    · exact lt_abs.mpr (Or.inl (by linarith))
  have hGr : ∀ x, shift (Real.log 2 / 2) g (Real.log 2 - x) = -shift (Real.log 2 / 2) g x := by
    intro x
    simp only [shift]
    rw [← hg.odd]
    congr 1; ring
  have hA : ∀ y, autocorr (shift (Real.log 2 / 2) g) y = autocorr g y := autocorr_shift _ g
  have hS : (∫ w, shift (Real.log 2 / 2) g w ^ 2) = ∫ w, g w ^ 2 :=
    integral_sub_right_eq_self (μ := volume) (fun w => g w ^ 2) (Real.log 2 / 2)
  have hΦ : ∀ y, 0 ≤ y → y ≤ Real.log 2 → HasSum (fun k : ℤ => 4 * Real.log 2
      * coefG (Real.log 2) (shift (Real.log 2 / 2) g) k * Real.cos (Real.pi * k * y / Real.log 2))
      ((fun y => 2 * autocorr g y) y) := by
    intro y hy0 hyL
    have := hasSum_Phi hL hy0 hyL hGc hGs
    rwa [hA] at this
  have hform := form_ge' hL (coefG_nonneg _ _) (hasSum_coefG hL hGc hGs).summable hΦ (levy_int_odd_two hg)
    (-149257 / 125000) c0_le omF pF omF_bound pF_bound omF_le pF_le
  have hodd := odd_diag_ge hGc hGs hGr
  rw [hS] at hodd
  rw [weilS_odd_two_eq hg]
  exact hodd.trans hform

/-- The odd sector at level 2 is nonnegative. -/
theorem oddPos_two : OddPos 2 := fun g hg =>
  le_trans (mul_nonneg (by norm_num) (integral_nonneg fun w => sq_nonneg _)) (oddSector_two_ge hg)

/-- **Stationary positivity at length `log 2`**: the even positivity at level 2 and `oddPos_two`. -/
theorem statPos_log_two : StatPos (Real.log 2) :=
  statPos_of_sectors one_lt_two
    (fun g hg => RH.LevelThree.Band.Wire.weilForm_nonneg_of_le_seven_halves one_lt_two (by norm_num) g hg) oddPos_two

/-- **The Levinson door with its base shown.** The cross Cauchy–Schwarz inequalities for every `n ≥ 2` give RH. Proof path:
the widening step in Levinson's form with nothing else assumed. -/
theorem riemannHypothesis_of_cross_two
    (hc : ∀ n : ℕ, 2 ≤ n → Cross (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1))) : _root_.RiemannHypothesis :=
  riemannHypothesis_of_cross (m := 2) le_rfl (by simpa using statPos_log_two) hc

/-- **The Levinson door from level 3.** The odd sector at level 3 (pole term included) and the cross inequalities for every
`n ≥ 3` give RH; the even sector at level 3 is the `weilForm_nonneg_of_le_seven_halves`. Proof path: the door's open
inputs with everything removed. -/
theorem _root_.RH.LevinsonStep.riemannHypothesis_of_oddPos_three_of_cross (ho : OddPos 3)
    (hc : ∀ n : ℕ, 3 ≤ n → Cross (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1))) : _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_cross (m := 3) (by norm_num) ?_ hc
  have h3 : StatPos (Real.log 3) :=
    statPos_of_sectors (by norm_num)
      (fun g hg => RH.LevelThree.Band.Wire.weilForm_nonneg_of_le_seven_halves (by norm_num) (by norm_num) g hg) ho
  simpa using h3

end OddWindow

end RH.OddSectorTwo

#print axioms RH.OddSectorTwo.form_ge'
#print axioms RH.OddSectorTwo.odd_diag_ge
#print axioms RH.OddSectorTwo.weilS_odd_two_eq
#print axioms RH.OddSectorTwo.oddSector_two_ge
#print axioms RH.OddSectorTwo.oddPos_two
#print axioms RH.OddSectorTwo.statPos_log_two
#print axioms RH.OddSectorTwo.riemannHypothesis_of_cross_two
#print axioms RH.LevinsonStep.riemannHypothesis_of_oddPos_three_of_cross
