-- VENDORED from intake/raw/plans_2026-11-12/door_h3_level_two/OddSector.lean@18a87634 (whole file, sealed as it is; source sha256 7243ceead6d1756eedd9ccadabd27ffd03761ee8285ea567d580d8f0e9e7d6d1): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own. Builds on `Parity` and `Bounds` (this folder).
import Vendor.Whole.Nov12.Parity
import Definitions.Def_U63_Bounds
import Vendor.Nov12.Bounds
import Theorems.Thm_RH_DoorH3_levyW_eq
import Theorems.Thm_RH_DoorH3_sinh_le_poly
import Theorems.Thm_RH_DoorH3_poly_le_sinh
import Theorems.Thm_RH_DoorH3_levyW_ge
import Theorems.Thm_RH_DoorH3_levyW_le
import Theorems.Thm_RH_DoorH3_abs_one_sub_cos_div_le
import Theorems.Thm_RH_DoorH3_intervalIntegrable_cin
import Theorems.Thm_RH_DoorH3_Cin_mono
import Theorems.Thm_RH_DoorH3_integral_one_sub_cos_div
import Theorems.Thm_RH_DoorH3_pow_two_mul_I'
import Theorems.Thm_RH_DoorH3_cosT_eq_re
import Theorems.Thm_RH_DoorH3_cosT_bound
import Theorems.Thm_RH_DoorH3_cosT_succ_split
import Theorems.Thm_RH_DoorH3_cinPoly_le
import Theorems.Thm_RH_DoorH3_integral_cinPoly
import Theorems.Thm_RH_DoorH3_Cin_ge
import Theorems.Thm_RH_DoorH3_integral_rho_one_sub_cos
import Theorems.Thm_RH_DoorH3_levyCos_ge
import Theorems.Thm_RH_DoorH3_poleCos_eq
import Theorems.Thm_RH_DoorH3_levyHead_le
import Theorems.Thm_RH_DoorH3_levyW_le_head
import Theorems.Thm_RH_DoorH3_exp_neg_half_log_two
import Theorems.Thm_RH_DoorH3_integral_exp_Ioi_log_two
import Theorems.Thm_RH_DoorH3_exp_mul_log_two
import Theorems.Thm_RH_DoorH3_integrableOn_exp_Ioi
import Theorems.Thm_RH_DoorH3_integral_levyHead
import Theorems.Thm_RH_DoorH3_integral_levyW_Ioi_ge
import Theorems.Thm_RH_DoorH3_integral_levyW_Ioi_le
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
import Definitions.Def_U63_LevelTwoForm
import Vendor.Nov12.LevelTwoForm
import Theorems.Thm_RH_DoorH3_phiV_end
import Theorems.Thm_RH_DoorH3_form_two
import Theorems.Thm_RH_DoorH3_intervalIntegrable_of_bound
import Theorems.Thm_RH_DoorH3_one_sub_cos_nonneg
import Theorems.Thm_RH_DoorH3_intervalIntegrable_levyW_one_sub_cos
import Theorems.Thm_RH_DoorH3_intervalIntegrable_levyW_phiV
import Theorems.Thm_RH_DoorH3_hasSum_phiV_sub
import Theorems.Thm_RH_DoorH3_coef_summable
import Theorems.Thm_RH_DoorH3_summable_coef_mul
import Theorems.Thm_RH_DoorH3_levy_ge
import Theorems.Thm_RH_DoorH3_hasSum_pole
import Theorems.Thm_RH_DoorH3_form_two_ge
import Definitions.Def_U63_Fourier
import Vendor.Nov12.Fourier
import Theorems.Thm_RH_DoorH3_hasSum_of_eq
import Theorems.Thm_RH_DoorH3_hasSum_conj_mul_fourierCoeffOn
import Theorems.Thm_RH_DoorH3_intervalIntegral_eq_integral_of_supp
import Theorems.Thm_RH_DoorH3_memLp_Ioc_of_bound
import Theorems.Thm_RH_DoorH3_fourierCoeffOn_shift
import Theorems.Thm_RH_DoorH3_hasSum_convStar_self
import Theorems.Thm_RH_DoorH3_coef_nonneg
import Theorems.Thm_RH_DoorH3_fV_supp
import Theorems.Thm_RH_DoorH3_fV_measurable
import Theorems.Thm_RH_DoorH3_fV_bound
import Theorems.Thm_RH_DoorH3_hasSum_phiV
import Theorems.Thm_RH_DoorH3_hasSum_coef

/-!
# The odd sector in the Fourier basis of period `2L`

For an odd vector (`v (−i) = −v i`), `f = Σ v_j U_j` is `i·h` with `h` real and odd about `L/2` (`fV_eq_I`, `hOdd_reflect`),
so its Fourier coefficient on `(0, 2L]` has `‖f̂_k‖² = ((∫₀ᴸ h sin(πk·/L))² + (∫₀ᴸ h cos(πk·/L))²)/(4L²)` (`coef_odd`), where the
cosine integral vanishes for even `k` and the sine integral for odd `k` (`int_h_cos_even`, `int_h_sin_odd`). Hence
`‖f̂_k‖² = (∫₀ᴸ h ψ_k)²/(4L²)` with `ψ_k = cos(πk·/L)` for odd `k`, `sin(πk·/L)` for even `k` (`coef_odd_psi`), and
`‖f̂_0‖² = 0`. The Gram matrix of `ψ_1, ψ_2, …` on `[0, L]` is `L(½ δ_jk + B_jk/π)` (`gram`), and a Cauchy–Schwarz step
(`cs_bound`) turns a matrix inequality for it into a bound on `Σ_k m_k (∫ h ψ_k)²` by `∫ h² = v·v` (`integral_hOdd_sq`).
On the path: the low modes of an odd vector carry at most a computable fraction of its mass, which is the odd-sector bound.
-/

set_option autoImplicit false
noncomputable section

namespace RH.DoorH3

open MeasureTheory RH.ConnesVS RH.ConnesVSQuad
open scoped ComplexConjugate

/-! ## Odd vectors -/

lemma Ub_reflect {L : ℝ} (hL : 0 < L) (n : ℤ) (x : ℝ) : Ub L n (L - x) = Ub L (-n) x := by
  unfold Ub
  by_cases hx : x ∈ Set.Icc 0 L
  · have hx' : L - x ∈ Set.Icc 0 L := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx]
    congr 1
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have : 2 * (Real.pi : ℂ) * Complex.I * n * ((L - x : ℝ) : ℂ) / L
        = 2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * x / L + n * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · have hx' : L - x ∉ Set.Icc 0 L := fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]

lemma Ub_neg_conj (L : ℝ) (n : ℤ) (x : ℝ) : Ub L (-n) x = conj (Ub L n x) := by
  unfold Ub
  by_cases hx : x ∈ Set.Icc 0 L
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]
    push_cast
    ring
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, map_zero]

variable {L : ℝ} {N : ℕ} {v : Idx N → ℝ}

/-- For an odd vector, `f(L − x) = −f(x)`. -/
lemma fV_reflect (hL : 0 < L) (hv : ∀ i, v i.neg = -v i) (x : ℝ) : fV L v (L - x) = -fV L v x := by
  unfold fV
  simp_rw [Ub_reflect hL]
  rw [← Equiv.sum_comp (negPerm N), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [negPerm_apply]
  rw [hv i]
  change ((-v i : ℝ) : ℂ) * Ub L (-(-i.1)) x = -((v i : ℂ) * Ub L i.1 x)
  rw [neg_neg]; push_cast; ring

/-- For an odd vector, `conj f = −f`. -/
lemma fV_conj (hv : ∀ i, v i.neg = -v i) (x : ℝ) : conj (fV L v x) = -fV L v x := by
  unfold fV
  rw [map_sum]
  simp_rw [map_mul, Complex.conj_ofReal, ← Ub_neg_conj]
  rw [← Equiv.sum_comp (negPerm N), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [negPerm_apply]
  rw [hv i]
  change ((-v i : ℝ) : ℂ) * Ub L (-(-i.1)) x = -((v i : ℂ) * Ub L i.1 x)
  rw [neg_neg]; push_cast; ring

/-- The real function `h = Im f`, `f = Σ v_j U_j`. -/
def hOdd (L : ℝ) {N : ℕ} (v : Idx N → ℝ) (x : ℝ) : ℝ := (fV L v x).im

lemma fV_eq_I (hv : ∀ i, v i.neg = -v i) (x : ℝ) : fV L v x = (hOdd L v x : ℂ) * Complex.I := by
  have hre : (fV L v x).re = 0 := by
    have h := congrArg Complex.re (fV_conj (L := L) hv x)
    rw [Complex.conj_re, Complex.neg_re] at h
    linarith
  apply Complex.ext <;> simp [hOdd, hre]

lemma hOdd_reflect (hL : 0 < L) (hv : ∀ i, v i.neg = -v i) (x : ℝ) : hOdd L v (L - x) = -hOdd L v x := by
  unfold hOdd; rw [fV_reflect hL hv, Complex.neg_im]

lemma hOdd_measurable : Measurable (hOdd L v) := Complex.measurable_im.comp (fV_measurable L v)

lemma hOdd_bound (x : ℝ) : |hOdd L v x| ≤ ∑ i, |v i| * |L ^ (-(1/2:ℝ))| :=
  (Complex.abs_im_le_norm _).trans (fV_bound L v x)

lemma hOdd_supp : ∀ x, x ∉ Set.Icc 0 L → hOdd L v x = 0 := fun x hx => by
  simp [hOdd, fV_supp v x hx]

lemma intervalIntegrable_hOdd_mul {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun x => hOdd L v x * g x) volume a b := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hg.continuousOn
  refine intervalIntegrable_of_bound (C := (∑ i, |v i| * |L ^ (-(1/2:ℝ))|) * C)
    (f := fun x => hOdd L v x * g x) (hOdd_measurable.mul hg.measurable) hab fun x hx => ?_
  rw [abs_mul]
  have h2 := hC x (Set.Ioc_subset_Icc_self hx)
  rw [Real.norm_eq_abs] at h2
  exact mul_le_mul (hOdd_bound x) h2 (abs_nonneg _) (by positivity)

lemma _root_.IntervalIntegrable.ofReal' {f : ℝ → ℝ} {a b : ℝ} (h : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x => (f x : ℂ)) volume a b := ⟨h.1.ofReal, h.2.ofReal⟩

/-! ## The Fourier coefficients of an odd vector -/

/-- **`‖f̂_k‖²` for an odd vector.** `coef L v k = ((∫₀ᴸ h sin(πk·/L))² + (∫₀ᴸ h cos(πk·/L))²)/(4L²)`, `h = Im f`. -/
lemma coef_odd (hL : 0 < L) (hv : ∀ i, v i.neg = -v i) (k : ℤ) :
    coef L v k = ((∫ x in (0:ℝ)..L, hOdd L v x * Real.sin (Real.pi * k * x / L)) ^ 2
      + (∫ x in (0:ℝ)..L, hOdd L v x * Real.cos (Real.pi * k * x / L)) ^ 2) / (4 * L ^ 2) := by
  unfold coef
  rw [dif_pos hL, fourierCoeffOn_eq_integral]
  simp only [sub_zero, fourier_coe_apply, smul_eq_mul]
  set G : ℝ → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (x : ℂ) / ((2 * L : ℝ) : ℂ))
    * fV L v x with hG
  have hGs : ∀ x, x ∉ Set.Icc 0 L → G x = 0 := fun x hx => by simp [hG, fV_supp v x hx]
  have h1 : ∫ x in (0:ℝ)..2 * L, G x = ∫ x in (0:ℝ)..L, G x := by
    rw [intervalIntegral_eq_integral_of_supp hGs le_rfl (by linarith) hL.le,
      intervalIntegral_eq_integral_of_supp hGs le_rfl le_rfl hL.le]
  have hpt : ∀ x, G x = ((hOdd L v x * Real.sin (Real.pi * k * x / L) : ℝ) : ℂ)
      + ((hOdd L v x * Real.cos (Real.pi * k * x / L) : ℝ) : ℂ) * Complex.I := by
    intro x
    simp only [hG]
    rw [fV_eq_I hv x]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((-k : ℤ) : ℂ) * (x : ℂ) / ((2 * L : ℝ) : ℂ)
        = ((-(Real.pi * k * x / L) : ℝ) : ℂ) * Complex.I := by
      have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      push_cast; field_simp
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hA := intervalIntegrable_hOdd_mul (L := L) (v := v)
    (by fun_prop : Continuous fun x : ℝ => Real.sin (Real.pi * k * x / L)) hL.le
  have hB := intervalIntegrable_hOdd_mul (L := L) (v := v)
    (by fun_prop : Continuous fun x : ℝ => Real.cos (Real.pi * k * x / L)) hL.le
  have h2 : ∫ x in (0:ℝ)..L, G x = ((∫ x in (0:ℝ)..L, hOdd L v x * Real.sin (Real.pi * k * x / L) : ℝ) : ℂ)
      + ((∫ x in (0:ℝ)..L, hOdd L v x * Real.cos (Real.pi * k * x / L) : ℝ) : ℂ) * Complex.I := by
    simp_rw [hpt]
    rw [intervalIntegral.integral_add hA.ofReal' (hB.ofReal'.mul_const _),
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  rw [h1, h2, Complex.real_smul, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
    Complex.sq_norm, Complex.normSq_add_mul_I]
  field_simp
  ring

/-- For an odd vector the cosine integrals vanish at even `k`. -/
lemma int_h_cos_even (hL : 0 < L) (hv : ∀ i, v i.neg = -v i) {k : ℤ} (hk : Even k) :
    ∫ x in (0:ℝ)..L, hOdd L v x * Real.cos (Real.pi * k * x / L) = 0 := by
  set I := ∫ x in (0:ℝ)..L, hOdd L v x * Real.cos (Real.pi * k * x / L)
  have h := intervalIntegral.integral_comp_sub_left (fun x => hOdd L v x * Real.cos (Real.pi * k * x / L))
    (a := 0) (b := L) L
  simp only [sub_self, sub_zero] at h
  have hpt : ∀ x, hOdd L v (L - x) * Real.cos (Real.pi * k * (L - x) / L)
      = -(hOdd L v x * Real.cos (Real.pi * k * x / L)) := by
    intro x
    rw [hOdd_reflect hL hv]
    have : Real.pi * k * (L - x) / L = k * Real.pi - Real.pi * k * x / L := by field_simp
    rw [this, Real.cos_sub, Real.cos_int_mul_pi, Real.sin_int_mul_pi, hk.neg_one_zpow]
    ring
  simp_rw [hpt, intervalIntegral.integral_neg] at h
  linarith

/-- For an odd vector the sine integrals vanish at odd `k`. -/
lemma int_h_sin_odd (hL : 0 < L) (hv : ∀ i, v i.neg = -v i) {k : ℤ} (hk : Odd k) :
    ∫ x in (0:ℝ)..L, hOdd L v x * Real.sin (Real.pi * k * x / L) = 0 := by
  have h := intervalIntegral.integral_comp_sub_left (fun x => hOdd L v x * Real.sin (Real.pi * k * x / L))
    (a := 0) (b := L) L
  simp only [sub_self, sub_zero] at h
  have hpt : ∀ x, hOdd L v (L - x) * Real.sin (Real.pi * k * (L - x) / L)
      = -(hOdd L v x * Real.sin (Real.pi * k * x / L)) := by
    intro x
    rw [hOdd_reflect hL hv]
    have : Real.pi * k * (L - x) / L = k * Real.pi - Real.pi * k * x / L := by field_simp
    rw [this, Real.sin_sub, Real.cos_int_mul_pi, Real.sin_int_mul_pi, hk.neg_one_zpow]
    ring
  simp_rw [hpt, intervalIntegral.integral_neg] at h
  linarith

/-- `ψ_k = cos(πk·/L)` for odd `k`, `sin(πk·/L)` for even `k`. -/
def psi (L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if k % 2 = 1 then Real.cos (Real.pi * k * x / L) else Real.sin (Real.pi * k * x / L)

lemma psi_continuous (L : ℝ) (k : ℕ) : Continuous (psi L k) := by
  unfold psi; split_ifs <;> fun_prop

/-- **`‖f̂_{±k}‖²` for an odd vector through `ψ_k`.** `coef L v (±k) = (∫₀ᴸ h ψ_k)²/(4L²)`. -/
lemma coef_odd_psi (hL : 0 < L) (hv : ∀ i, v i.neg = -v i) (k : ℕ) :
    coef L v k = (∫ x in (0:ℝ)..L, hOdd L v x * psi L k x) ^ 2 / (4 * L ^ 2) ∧
    coef L v (-k) = (∫ x in (0:ℝ)..L, hOdd L v x * psi L k x) ^ 2 / (4 * L ^ 2) := by
  have hcos_neg : ∀ x, Real.cos (Real.pi * ((-k : ℤ) : ℝ) * x / L) = Real.cos (Real.pi * (k : ℝ) * x / L) := by
    intro x; push_cast; rw [show Real.pi * -(k : ℝ) * x / L = -(Real.pi * k * x / L) by ring, Real.cos_neg]
  have hsin_neg : ∀ x, Real.sin (Real.pi * ((-k : ℤ) : ℝ) * x / L) = -Real.sin (Real.pi * (k : ℝ) * x / L) := by
    intro x; push_cast; rw [show Real.pi * -(k : ℝ) * x / L = -(Real.pi * k * x / L) by ring, Real.sin_neg]
  have hneg : coef L v (-k) = coef L v k := by
    rw [coef_odd hL hv, coef_odd hL hv]
    have e1 : ∫ x in (0:ℝ)..L, hOdd L v x * Real.sin (Real.pi * ((-k : ℤ) : ℝ) * x / L)
        = -∫ x in (0:ℝ)..L, hOdd L v x * Real.sin (Real.pi * ((k : ℤ) : ℝ) * x / L) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [hsin_neg]; push_cast; ring
    have e2 : ∫ x in (0:ℝ)..L, hOdd L v x * Real.cos (Real.pi * ((-k : ℤ) : ℝ) * x / L)
        = ∫ x in (0:ℝ)..L, hOdd L v x * Real.cos (Real.pi * ((k : ℤ) : ℝ) * x / L) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [hcos_neg]; push_cast; ring
    rw [e1, e2]
    ring
  rw [hneg]
  refine ⟨?_, ?_⟩ <;>
  · rw [coef_odd hL hv]
    simp only [Int.cast_natCast]
    unfold psi
    rcases Nat.even_or_odd k with he | ho
    · have h2 : k % 2 = 0 := Nat.even_iff.mp he
      simp only [h2, zero_ne_one, if_false]
      have := int_h_cos_even hL hv (k := k) (by exact_mod_cast he)
      simp only [Int.cast_natCast] at this
      rw [this]; ring
    · have h2 : k % 2 = 1 := Nat.odd_iff.mp ho
      simp only [h2, if_true]
      have := int_h_sin_odd hL hv (k := k) (by exact_mod_cast ho)
      simp only [Int.cast_natCast] at this
      rw [this]; ring

/-- For an odd vector `‖f̂_0‖² = 0`. -/
lemma coef_odd_zero (hL : 0 < L) (hv : ∀ i, v i.neg = -v i) : coef L v 0 = 0 := by
  rw [coef_odd hL hv]
  have := int_h_cos_even hL hv (k := 0) ⟨0, by norm_num⟩
  simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Real.sin_zero, Real.cos_zero, mul_one,
    intervalIntegral.integral_zero] at this ⊢
  rw [this]; ring

/-- `∫ h² = v·v` over `ℝ` and over `[0, L]`. -/
lemma integral_hOdd_sq (hL : 0 < L) (hv : ∀ i, v i.neg = -v i) :
    ∫ x in (0:ℝ)..L, hOdd L v x ^ 2 = v ⬝ᵥ v := by
  have h0 := phiV_eq hL le_rfl v
  rw [phiV_zero hL, neg_zero, convStar_self_zero, ← Complex.ofReal_add, Complex.ofReal_re] at h0
  have hn : ∀ x, ‖fV L v x‖ ^ 2 = hOdd L v x ^ 2 := by
    intro x; rw [fV_eq_I hv x, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hn] at h0
  have hs : ∀ x, x ∉ Set.Icc 0 L → hOdd L v x ^ 2 = 0 := fun x hx => by rw [hOdd_supp x hx]; ring
  have : ∫ x in (0:ℝ)..L, hOdd L v x ^ 2 = ∫ x, hOdd L v x ^ 2 := by
    rw [intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hs
  rw [this]
  linarith

/-! ## The Gram matrix of `ψ_1, ψ_2, …` -/

lemma integral_cos_int (hL : 0 < L) (n : ℤ) :
    ∫ x in (0:ℝ)..L, Real.cos (Real.pi * n * x / L) = if n = 0 then L else 0 := by
  split_ifs with hn
  · subst hn; simp
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hc : Real.pi * n / L ≠ 0 := by positivity
    have hd : ∀ x ∈ Set.uIcc (0:ℝ) L, HasDerivAt (fun x => Real.sin (Real.pi * n * x / L) / (Real.pi * n / L))
        (Real.cos (Real.pi * n * x / L)) x := by
      intro x _
      have hl : HasDerivAt (fun x : ℝ => Real.pi * n * x / L) (Real.pi * n / L) x := by
        simpa using ((hasDerivAt_id x).const_mul (Real.pi * n)).div_const L
      exact (hl.sin.div_const _).congr_deriv (by field_simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun x : ℝ =>
      Real.cos (Real.pi * n * x / L)).intervalIntegrable _ _)]
    have : Real.pi * n * L / L = n * Real.pi := by field_simp
    simp [this, Real.sin_int_mul_pi]

lemma integral_sin_int (hL : 0 < L) (n : ℤ) (hn : n ≠ 0) :
    ∫ x in (0:ℝ)..L, Real.sin (Real.pi * n * x / L) = L * (1 - (-1 : ℝ) ^ n) / (Real.pi * n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) L, HasDerivAt (fun x => -Real.cos (Real.pi * n * x / L) / (Real.pi * n / L))
      (Real.sin (Real.pi * n * x / L)) x := by
    intro x _
    have hl : HasDerivAt (fun x : ℝ => Real.pi * n * x / L) (Real.pi * n / L) x := by
      simpa using ((hasDerivAt_id x).const_mul (Real.pi * n)).div_const L
    exact ((hl.cos.neg).div_const _).congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun x : ℝ =>
    Real.sin (Real.pi * n * x / L)).intervalIntegrable _ _)]
  have : Real.pi * n * L / L = n * Real.pi := by field_simp
  simp only [this, Real.cos_int_mul_pi, mul_zero, zero_div, Real.cos_zero]
  field_simp
  ring

/-- `B_jk = 2k/(k² − j²)` for `j` odd, `k` even; `2j/(j² − k²)` for `j` even, `k` odd; `0` for equal parity. -/
def gB (j k : ℕ) : ℝ :=
  if (j + k) % 2 = 0 then 0 else if j % 2 = 1 then 2 * k / ((k:ℝ) ^ 2 - (j:ℝ) ^ 2) else 2 * j / ((j:ℝ) ^ 2 - (k:ℝ) ^ 2)

/-- **The Gram matrix.** For `j, k ≥ 1`, `∫₀ᴸ ψ_j ψ_k = L(½ [j = k] + B_jk/π)`. -/
lemma gram (hL : 0 < L) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ∫ x in (0:ℝ)..L, psi L j x * psi L k x = L * ((if j = k then 1 / 2 else 0) + gB j k / Real.pi) := by
  have hsum : ((j : ℤ) + k) ≠ 0 := by omega
  have hπ := Real.pi_pos
  -- the cosines of `π(j ± k)x/L`
  have cm : ∫ x in (0:ℝ)..L, Real.cos (Real.pi * (((j : ℤ) - k : ℤ) : ℝ) * x / L) = if j = k then L else 0 := by
    rw [integral_cos_int hL]
    congr 1
    apply propext; constructor <;> intro h <;> omega
  have cp : ∫ x in (0:ℝ)..L, Real.cos (Real.pi * (((j : ℤ) + k : ℤ) : ℝ) * x / L) = 0 := by
    rw [integral_cos_int hL, if_neg hsum]
  have hcc : ∀ x, Real.cos (Real.pi * j * x / L) * Real.cos (Real.pi * k * x / L)
      = (Real.cos (Real.pi * (((j : ℤ) - k : ℤ) : ℝ) * x / L) + Real.cos (Real.pi * (((j : ℤ) + k : ℤ) : ℝ) * x / L)) / 2 := by
    intro x; push_cast
    rw [show Real.pi * ((j:ℝ) - k) * x / L = Real.pi * j * x / L - Real.pi * k * x / L by ring,
      show Real.pi * ((j:ℝ) + k) * x / L = Real.pi * j * x / L + Real.pi * k * x / L by ring,
      Real.cos_sub, Real.cos_add]; ring
  have hss : ∀ x, Real.sin (Real.pi * j * x / L) * Real.sin (Real.pi * k * x / L)
      = (Real.cos (Real.pi * (((j : ℤ) - k : ℤ) : ℝ) * x / L) - Real.cos (Real.pi * (((j : ℤ) + k : ℤ) : ℝ) * x / L)) / 2 := by
    intro x; push_cast
    rw [show Real.pi * ((j:ℝ) - k) * x / L = Real.pi * j * x / L - Real.pi * k * x / L by ring,
      show Real.pi * ((j:ℝ) + k) * x / L = Real.pi * j * x / L + Real.pi * k * x / L by ring,
      Real.cos_sub, Real.cos_add]; ring
  -- `cos(a) sin(b) = (sin(a + b) − sin(a − b))/2`
  have hcs : ∀ (a b : ℕ) x, Real.cos (Real.pi * a * x / L) * Real.sin (Real.pi * b * x / L)
      = (Real.sin (Real.pi * (((a : ℤ) + b : ℤ) : ℝ) * x / L) - Real.sin (Real.pi * (((a : ℤ) - b : ℤ) : ℝ) * x / L)) / 2 := by
    intro a b x; push_cast
    rw [show Real.pi * ((a:ℝ) + b) * x / L = Real.pi * a * x / L + Real.pi * b * x / L by ring,
      show Real.pi * ((a:ℝ) - b) * x / L = Real.pi * a * x / L - Real.pi * b * x / L by ring,
      Real.sin_add, Real.sin_sub]; ring
  have hcont : ∀ m : ℤ, IntervalIntegrable (fun x => Real.cos (Real.pi * m * x / L)) volume 0 L := fun m =>
    (by fun_prop : Continuous fun x : ℝ => Real.cos (Real.pi * m * x / L)).intervalIntegrable _ _
  have hconts : ∀ m : ℤ, IntervalIntegrable (fun x => Real.sin (Real.pi * m * x / L)) volume 0 L := fun m =>
    (by fun_prop : Continuous fun x : ℝ => Real.sin (Real.pi * m * x / L)).intervalIntegrable _ _
  -- the mixed integral, `a` odd and `b` even (or the reverse): `(L/π)·2b/(b² − a²)`
  have mixed : ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b → (a + b) % 2 = 1 →
      ∫ x in (0:ℝ)..L, Real.cos (Real.pi * a * x / L) * Real.sin (Real.pi * b * x / L)
        = L * (2 * b / ((b:ℝ) ^ 2 - (a:ℝ) ^ 2)) / Real.pi := by
    intro a b ha hb hab
    simp_rw [hcs a b]
    have hp : ((a : ℤ) + b) ≠ 0 := by omega
    have hm : ((a : ℤ) - b) ≠ 0 := by omega
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hconts _) (hconts _),
      integral_sin_int hL _ hp, integral_sin_int hL _ hm]
    have o1 : (-1 : ℝ) ^ ((a : ℤ) + b) = -1 := Odd.neg_one_zpow (by
      rw [Int.odd_iff]; omega)
    have o2 : (-1 : ℝ) ^ ((a : ℤ) - b) = -1 := Odd.neg_one_zpow (by
      rw [Int.odd_iff]; omega)
    rw [o1, o2]
    have hab' : (b:ℝ) ^ 2 - (a:ℝ) ^ 2 ≠ 0 := by
      have : (a:ℝ) ≠ b := by exact_mod_cast (show a ≠ b by omega)
      intro h
      have : ((b:ℝ) - a) * (b + a) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.mp this with h1 | h1
      · exact ‹(a:ℝ) ≠ b› (by linarith)
      · have : (0:ℝ) < b + a := by positivity
        linarith
    have hp' : ((((a : ℤ) + b : ℤ) : ℝ)) = (a:ℝ) + b := by push_cast; ring
    have hm' : ((((a : ℤ) - b : ℤ) : ℝ)) = (a:ℝ) - b := by push_cast; ring
    rw [hp', hm']
    have hapb : (a:ℝ) + b ≠ 0 := by positivity
    have hamb : (a:ℝ) - b ≠ 0 := by
      have : (a:ℝ) ≠ b := by exact_mod_cast (show a ≠ b by omega)
      exact sub_ne_zero.mpr this
    field_simp
    ring
  unfold psi gB
  rcases Nat.even_or_odd j with hje | hjo <;> rcases Nat.even_or_odd k with hke | hko
  · -- both even: sines
    have h1 : j % 2 = 0 := Nat.even_iff.mp hje
    have h2 : k % 2 = 0 := Nat.even_iff.mp hke
    have h3 : (j + k) % 2 = 0 := by omega
    simp only [h1, h2, h3, zero_ne_one, if_false, if_true, zero_div, add_zero]
    simp_rw [hss]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hcont _) (hcont _), cm, cp]
    split_ifs <;> ring
  · -- `j` even, `k` odd: `sin_j cos_k`
    have h1 : j % 2 = 0 := Nat.even_iff.mp hje
    have h2 : k % 2 = 1 := Nat.odd_iff.mp hko
    have h3 : (j + k) % 2 = 1 := by omega
    have hne : j ≠ k := by omega
    simp only [h1, h2, h3, zero_ne_one, if_false, if_true, one_ne_zero, hne]
    simp_rw [mul_comm (Real.sin _)]
    rw [mixed k j hk hj (by omega)]
    ring
  · -- `j` odd, `k` even: `cos_j sin_k`
    have h1 : j % 2 = 1 := Nat.odd_iff.mp hjo
    have h2 : k % 2 = 0 := Nat.even_iff.mp hke
    have h3 : (j + k) % 2 = 1 := by omega
    have hne : j ≠ k := by omega
    simp only [h1, h2, h3, zero_ne_one, if_false, if_true, one_ne_zero, hne]
    rw [mixed j k hj hk h3]
    ring
  · -- both odd: cosines
    have h1 : j % 2 = 1 := Nat.odd_iff.mp hjo
    have h2 : k % 2 = 1 := Nat.odd_iff.mp hko
    have h3 : (j + k) % 2 = 0 := by omega
    simp only [h1, h2, h3, if_true, zero_div, add_zero]
    simp_rw [hcc]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hcont _) (hcont _), cm, cp]
    split_ifs <;> ring

/-! ## The Cauchy–Schwarz step -/

/-- **Cauchy–Schwarz against a Gram certificate.** For `h` on `[0, L]`, functions `ψ_k` (`k < n`), weights `m_k > 0` and
`λ > 0` with `Σ_{j,k} b_j b_k ∫ψ_jψ_k ≤ λ Σ_k b_k²/m_k` for every `b`, `Σ_k m_k (∫ h ψ_k)² ≤ λ ∫ h²`. -/
lemma cs_bound {n : ℕ} (h : ℝ → ℝ) (ψ : ℕ → ℝ → ℝ) (m : ℕ → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hm : ∀ k ∈ Finset.range n, 0 < m k)
    (hh2 : IntervalIntegrable (fun x => h x ^ 2) volume 0 L)
    (hhψ : ∀ k, IntervalIntegrable (fun x => h x * ψ k x) volume 0 L)
    (hψψ : ∀ j k, IntervalIntegrable (fun x => ψ j x * ψ k x) volume 0 L)
    (hcert : ∀ b : ℕ → ℝ, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      b j * b k * ∫ x in (0:ℝ)..L, ψ j x * ψ k x ≤ lam * ∑ k ∈ Finset.range n, b k ^ 2 / m k) (hL : 0 ≤ L) :
    ∑ k ∈ Finset.range n, m k * (∫ x in (0:ℝ)..L, h x * ψ k x) ^ 2 ≤ lam * ∫ x in (0:ℝ)..L, h x ^ 2 := by
  set a : ℕ → ℝ := fun k => ∫ x in (0:ℝ)..L, h x * ψ k x with ha
  set b : ℕ → ℝ := fun k => m k * a k with hb
  set G : ℝ → ℝ := fun x => ∑ k ∈ Finset.range n, b k * ψ k x with hG
  set X := ∑ k ∈ Finset.range n, m k * a k ^ 2 with hX
  have hGint : IntervalIntegrable (fun x => h x * G x) volume 0 L := by
    have : IntervalIntegrable (fun x => ∑ k ∈ Finset.range n, b k * (h x * ψ k x)) volume 0 L :=
      intervalIntegrable_fun_sum _ fun k _ => (hhψ k).const_mul _
    refine this.congr fun x _ => ?_
    simp only [hG, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hG2int : IntervalIntegrable (fun x => G x ^ 2) volume 0 L := by
    have : IntervalIntegrable (fun x => ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, b j * b k * (ψ j x * ψ k x))
        volume 0 L :=
      intervalIntegrable_fun_sum _ fun j _ => intervalIntegrable_fun_sum _ fun k _ => (hψψ j k).const_mul _
    refine this.congr fun x _ => ?_
    simp only [hG, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have hXeq : ∫ x in (0:ℝ)..L, h x * G x = X := by
    have : ∫ x in (0:ℝ)..L, h x * G x = ∫ x in (0:ℝ)..L, ∑ k ∈ Finset.range n, b k * (h x * ψ k x) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [hG, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [this, intervalIntegral.integral_finsetSum fun k _ => (hhψ k).const_mul _]
    simp only [intervalIntegral.integral_const_mul, hX, hb]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ha]; ring
  have hG2 : ∫ x in (0:ℝ)..L, G x ^ 2 ≤ lam * X := by
    have e : ∫ x in (0:ℝ)..L, G x ^ 2 = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        b j * b k * ∫ x in (0:ℝ)..L, ψ j x * ψ k x := by
      have : ∫ x in (0:ℝ)..L, G x ^ 2 = ∫ x in (0:ℝ)..L, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
          b j * b k * (ψ j x * ψ k x) := by
        refine intervalIntegral.integral_congr fun x _ => ?_
        simp only [hG, sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [this, intervalIntegral.integral_finsetSum fun j _ => intervalIntegrable_fun_sum _ fun k _ =>
        (hψψ j k).const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_finsetSum fun k _ => (hψψ j k).const_mul _]
      simp only [intervalIntegral.integral_const_mul]
    rw [e]
    refine (hcert b).trans (le_of_eq ?_)
    congr 1
    rw [hX]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := (hm k hk).ne'
    simp only [hb]
    field_simp
  -- `2 h G ≤ λ h² + G²/λ`, integrated
  have hpt : ∀ x, 2 * (h x * G x) ≤ lam * h x ^ 2 + G x ^ 2 / lam := by
    intro x
    have e : lam * h x ^ 2 + G x ^ 2 / lam - 2 * (h x * G x) = (lam * h x - G x) ^ 2 / lam := by
      field_simp; ring
    nlinarith [div_nonneg (sq_nonneg (lam * h x - G x)) hlam.le]
  have hint := intervalIntegral.integral_mono_on hL (hGint.const_mul 2)
    ((hh2.const_mul lam).add (hG2int.div_const lam)) fun x _ => hpt x
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hh2.const_mul lam)
    (hG2int.div_const lam), intervalIntegral.integral_const_mul, intervalIntegral.integral_div, hXeq] at hint
  have : (∫ x in (0:ℝ)..L, G x ^ 2) / lam ≤ X := by rw [div_le_iff₀ hlam]; linarith
  linarith

end RH.DoorH3

#print axioms RH.DoorH3.coef_odd
#print axioms RH.DoorH3.coef_odd_psi
#print axioms RH.DoorH3.coef_odd_zero
#print axioms RH.DoorH3.integral_hOdd_sq
#print axioms RH.DoorH3.gram
#print axioms RH.DoorH3.cs_bound
