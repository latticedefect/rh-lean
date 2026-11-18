-- VENDORED from intake/raw/plans_2026-11-10/wire_connes/WireConnes.lean@d53ba084e (whole file, sealed as it is; source sha256 2124ba6bbb4c211366a4fa683d382570e8ddf85befc640c4dcd5f467aaf6b33f): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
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
import Definitions.Def_U63_ConnesQuadGaps
import Vendor.Nov08.ConnesQuadGaps
import Theorems.Thm_RH_ConnesVSQuad_hk_line
import Theorems.Thm_RH_ConnesVSQuad_norm_hk_line_sq_le
import Theorems.Thm_RH_ConnesVSQuad_tendsto_hk_line
import Theorems.Thm_RH_ConnesVSQuad_tendsto_ftl2_line
import Theorems.Thm_RH_ConnesVSQuad_hU_of_ne_zero
import Theorems.Thm_RH_ConnesVSQuad_theorem_6_1'
import Theorems.Thm_RH_ConnesVSQuad_ne_zero_of_H3
import Theorems.Thm_RH_ConnesVSQuad_theorem_6_1''
import Theorems.Thm_RH_ConnesVSQuad_integral_exp_fourier
import Theorems.Thm_RH_ConnesVSQuad_memLp_conj_exp
import Theorems.Thm_RH_ConnesVSQuad_fourierCoeff_toLp_liftIoc
import Theorems.Thm_RH_ConnesVSQuad_summable_sq_of_fourierCoeffOn
import Theorems.Thm_RH_ConnesVSQuad_ftOn01_eq_ftl2
import Theorems.Thm_RH_ConnesVSQuad_theorem_6_1_L2
import Vendor.Whole.Nov08.Toeplitz
import Vendor.Nov08.ConnesQuadPhotonRow
import Theorems.Thm_RH_PhotonRow_heckeEig_eq_photon_iff
import Theorems.Thm_RH_PhotonRow_re_of_heckeEig_eq_photon
import Theorems.Thm_RH_PhotonRow_stripZero_heckeEig_ne_photon
import Theorems.Thm_RH_PhotonRow_zetaZero_heckeEig_ne_photon
import Theorems.Thm_RH_PhotonRow_zetaZero_heckeEig_ne_photon_nat
import Theorems.Thm_RH_PhotonRow_four_not_mem_badRungs
import Theorems.Thm_RH_PhotonRow_toep2_det
import Theorems.Thm_RH_PhotonRow_abs_le_of_toep2_posSemidef
import Theorems.Thm_RH_ConnectLeeYang_rh_iff_realRooted_approximants
import Theorems.Thm_RH_ConnectLeeYang_rh_of_leeYang_approximants
import Theorems.Thm_RH_Connections_allLevels_iff_rh
import Theorems.Thm_RH_LevelThree_Band_Wire_riemannHypothesis_of_pfLevel_ge_four
import Theorems.Thm_RH_FoldOrbits_rh_iff_no_badRung

/-!
# The doors of the Connes–van Suijlekom results

Each door puts a result of the Connes–van Suijlekom intake on a route. The matrix of the Weil form in the basis `U_n`
on `[0, log x]` is the form of the same pairing as the Weil form on windows (`qForm_eq_pairing`, next to
`weilForm_eq_pairing_convStar`); ground states of special-form kernels whose transforms converge to `Ξ` give RH through
the real-rooted approximant equivalence (`riemannHypothesis_of_specialQ_ground_states`, and for the Weil matrix
`riemannHypothesis_of_weil_ground_states`, `riemannHypothesis_of_weil_pairing_ground_states`); photon-free positivity at
every level is the positivity of that pairing (`rh_iff_weilPairing_nonneg`, `riemannHypothesis_of_weilPairing_nonneg_ge_four`);
lowest eigenvectors of Hermitian Toeplitz matrices are Lee–Yang approximants (`rh_of_toeplitz_ground_states`); the photon
rung leaves the open band `(2, 4)` (`rh_iff_no_badRung_lt_four`).

The modules `Plans.Nov08.ConnesQuad*` are the intake files of `plans_2026-11-08/connes_quadratic/` laid out as in their
unit (`ConnesQuadArchLevy` is `ArchLevy.lean` cut to its lines 1-39, 50-71, 107-599 and importing `ConnesQuadProp41`).
-/

namespace RH.ConnesVSQuad.Wire

open MeasureTheory Filter Topology Matrix RH.ConnesVS
open scoped ArithmeticFunction ComplexOrder

/-! ## The transform on `[0, 1]` is entire -/

/-- For `g` square-integrable on `(0, 1]`, `ftOn01 g` is differentiable on all of `ℂ`. -/
theorem differentiable_ftOn01 {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 1))) :
    Differentiable ℂ (ftOn01 g) := by
  have hgi : IntegrableOn g (Set.Ioc 0 1) := hg.integrable one_le_two
  have hI : Set.uIoc (0:ℝ) 1 = Set.Ioc 0 1 := Set.uIoc_of_le zero_le_one
  intro z₀
  set C : ℝ := Real.exp (‖z₀‖ + 1) with hC
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (fun t : ℝ => g t * Complex.exp (-(Complex.I * z * (t : ℂ))))
      (volume.restrict (Set.uIoc 0 1)) := by
    intro z
    rw [hI]
    exact hgi.aestronglyMeasurable.mul (by fun_prop : Continuous fun t : ℝ =>
      Complex.exp (-(Complex.I * z * (t : ℂ)))).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable
      (fun t : ℝ => g t * (Complex.exp (-(Complex.I * z₀ * (t : ℂ))) * -(Complex.I * (t : ℂ))))
      (volume.restrict (Set.uIoc 0 1)) := by
    rw [hI]
    exact hgi.aestronglyMeasurable.mul (by fun_prop : Continuous fun t : ℝ =>
      Complex.exp (-(Complex.I * z₀ * (t : ℂ))) * -(Complex.I * (t : ℂ))).aestronglyMeasurable
  have hF_int : IntervalIntegrable (fun t : ℝ => g t * Complex.exp (-(Complex.I * z₀ * (t : ℂ)))) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.mono' (hgi.norm.mul_const (Real.exp ‖z₀‖)) ?_ ?_
    · have := hF_meas z₀; rwa [hI] at this
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul, Complex.norm_exp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      have hre : (-(Complex.I * z₀ * (t : ℂ))).re = z₀.im * t := by simp
      rw [hre]
      calc z₀.im * t ≤ |z₀.im| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht.1.le
        _ ≤ |z₀.im| * 1 := by gcongr; exact ht.2
        _ ≤ ‖z₀‖ := by simpa using Complex.abs_im_le_norm z₀
  have h_bound : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (0:ℝ) 1 → ∀ z ∈ Metric.ball z₀ 1,
      ‖g t * (Complex.exp (-(Complex.I * z * (t : ℂ))) * -(Complex.I * (t : ℂ)))‖ ≤ ‖g t‖ * C := by
    refine Filter.Eventually.of_forall fun t ht z hz => ?_
    rw [hI] at ht
    have hz' : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have := norm_le_norm_add_norm_sub' z z₀
      rw [Metric.mem_ball, dist_eq_norm] at hz
      linarith
    rw [norm_mul, norm_mul, Complex.norm_exp, norm_neg, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hre : (-(Complex.I * z * (t : ℂ))).re = z.im * t := by simp
    rw [hre, hC]
    have h1 : z.im * t ≤ ‖z₀‖ + 1 :=
      calc z.im * t ≤ |z.im| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht.1.le
        _ ≤ |z.im| * 1 := by gcongr; exact ht.2
        _ ≤ ‖z‖ := by simpa using Complex.abs_im_le_norm z
        _ ≤ ‖z₀‖ + 1 := hz'
    calc Real.exp (z.im * t) * t ≤ Real.exp (‖z₀‖ + 1) * 1 :=
          mul_le_mul (Real.exp_le_exp.mpr h1) ht.2 ht.1.le (Real.exp_pos _).le
      _ = Real.exp (‖z₀‖ + 1) := mul_one _
  have h_bound_int : IntervalIntegrable (fun t : ℝ => ‖g t‖ * C) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hgi.norm.mul_const C
  have h_diff : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (0:ℝ) 1 → ∀ z ∈ Metric.ball z₀ 1,
      HasDerivAt (fun z : ℂ => g t * Complex.exp (-(Complex.I * z * (t : ℂ))))
        (g t * (Complex.exp (-(Complex.I * z * (t : ℂ))) * -(Complex.I * (t : ℂ)))) z := by
    refine Filter.Eventually.of_forall fun t _ z _ => ?_
    have h1 : HasDerivAt (fun z : ℂ => -(Complex.I * z * (t : ℂ))) (-(Complex.I * (t : ℂ))) z := by
      exact (hasDerivAt_mul_const (x := z) (-(Complex.I * (t : ℂ)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => by ring)
    exact h1.cexp.const_mul (g t)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (μ := volume) (a := 0) (b := 1)
    (F := fun z t => g t * Complex.exp (-(Complex.I * z * (t : ℂ))))
    (F' := fun z t => g t * (Complex.exp (-(Complex.I * z * (t : ℂ))) * -(Complex.I * (t : ℂ))))
    (x₀ := z₀) (s := Metric.ball z₀ 1) (bound := fun t => ‖g t‖ * C)
    (Metric.ball_mem_nhds z₀ one_pos) (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas
    h_bound h_bound_int h_diff
  exact key.2.differentiableAt

/-! ## Ground states of special-form kernels -/

/-- Mathlib's `RiemannHypothesis` follows from a sequence of real kernels `q k` of the special form
(`SpecialQ (q k) (a k) (b k)`) whose truncations are bounded below by `lam k` (H1), have a gap `δ k > 0` above `lam k`
on the vectors orthogonal to `ξ k` (H2), and admit even unit trial vectors close to `ξ k` with energy below
`lam k + ε` (H3), where `ξ k` is even and is the sequence of Fourier coefficients of a function `g k` square-integrable
on `(0, 1]`, provided `c k z · ĝ_k(σ_k z)` (`c k` entire and zero-free, `σ k ≠ 0`, `ĝ = ftOn01 g`) converges locally
uniformly to `xiLine`. -/
theorem riemannHypothesis_of_specialQ_ground_states (q : ℕ → ℤ → ℤ → ℝ) (a b : ℕ → ℤ → ℝ)
    (hq : ∀ k, SpecialQ (q k) (a k) (b k)) (lam δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k)
    (g : ℕ → ℝ → ℂ) (hg : ∀ k, MemLp (g k) 2 (volume.restrict (Set.Ioc 0 1))) (ξ : ℕ → ℤ → ℝ)
    (hcoef : ∀ k j, fourierCoeffOn zero_lt_one (g k) j = ξ k j)
    (H1 : ∀ k (N : ℕ) (v : Idx N → ℝ), lam k * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (q k) N *ᵥ v)
    (H2 : ∀ k (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ k i.1) = 0 →
      (lam k + δ k) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (q k) N *ᵥ v)
    (H3 : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' j, (extZ u j - ξ k j) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc (q k) N *ᵥ u < lam k + ε)
    (hev : ∀ k j, ξ k (-j) = ξ k j) (c : ℕ → ℂ → ℂ) (hcd : ∀ k, Differentiable ℂ (c k))
    (hc : ∀ k z, c k z ≠ 0) (σ : ℕ → ℝ) (hσ : ∀ k, σ k ≠ 0)
    (hconv : TendstoLocallyUniformly (fun k z => c k z * ftOn01 (g k) ((σ k : ℂ) * z))
      RH.ConnectLeeYang.xiLine atTop) :
    _root_.RiemannHypothesis := by
  refine RH.ConnectLeeYang.rh_iff_realRooted_approximants.mpr
    ⟨fun k z => c k z * ftOn01 (g k) ((σ k : ℂ) * z), fun k => ?_, fun k z hz => ?_, hconv⟩
  · exact (hcd k).mul ((differentiable_ftOn01 (hg k)).comp (differentiable_id.const_mul _))
  · have h0 := (mul_eq_zero.mp hz).resolve_left (hc k z)
    have him := RH.ConnesVSQuad.theorem_6_1_L2 (hq k) (lam k) (δ k) (hδ k) (g k) (hg k) (ξ k) (hcoef k)
      (H1 k) (H2 k) (H3 k) (hev k) _ h0
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
    exact (mul_eq_zero.mp him).resolve_left (hσ k)

/-! ## The Weil matrix -/

/-- Mathlib's `RiemannHypothesis` follows from a sequence of levels `x k > 1` at which the Weil matrix `qWeil (x k)`
(archimedean pairing, pole density `2 cosh(y/2)` and prime comb on `[0, log x]`, in the basis `U_n`) has a gap `δ k > 0`
above `lamStar (x k)`, the infimum of the Rayleigh quotients of its truncations, on the vectors orthogonal to `ξ k`
(H2), and admits even unit trial vectors close to `ξ k` with energy below `lamStar (x k) + ε` (H3), where `ξ k` is even
and is the sequence of Fourier coefficients of a function `g k` square-integrable on `(0, 1]`, provided
`c k z · ĝ_k(σ_k z)` (`c k` entire and zero-free, `σ k ≠ 0`, `ĝ = ftOn01 g`) converges locally uniformly to `xiLine`. -/
theorem riemannHypothesis_of_weil_ground_states (x : ℕ → ℝ) (hx : ∀ k, 1 < x k) (δ : ℕ → ℝ)
    (hδ : ∀ k, 0 < δ k) (g : ℕ → ℝ → ℂ) (hg : ∀ k, MemLp (g k) 2 (volume.restrict (Set.Ioc 0 1)))
    (ξ : ℕ → ℤ → ℝ) (hcoef : ∀ k j, fourierCoeffOn zero_lt_one (g k) j = ξ k j)
    (H2 : ∀ k (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ k i.1) = 0 →
      (lamStar (x k) + δ k) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (qWeil (x k)) N *ᵥ v)
    (H3 : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' j, (extZ u j - ξ k j) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc (qWeil (x k)) N *ᵥ u < lamStar (x k) + ε)
    (hev : ∀ k j, ξ k (-j) = ξ k j) (c : ℕ → ℂ → ℂ) (hcd : ∀ k, Differentiable ℂ (c k))
    (hc : ∀ k z, c k z ≠ 0) (σ : ℕ → ℝ) (hσ : ∀ k, σ k ≠ 0)
    (hconv : TendstoLocallyUniformly (fun k z => c k z * ftOn01 (g k) ((σ k : ℂ) * z))
      RH.ConnectLeeYang.xiLine atTop) :
    _root_.RiemannHypothesis := by
  refine RH.ConnectLeeYang.rh_iff_realRooted_approximants.mpr
    ⟨fun k z => c k z * ftOn01 (g k) ((σ k : ℂ) * z), fun k => ?_, fun k z hz => ?_, hconv⟩
  · exact (hcd k).mul ((differentiable_ftOn01 (hg k)).comp (differentiable_id.const_mul _))
  · have h0 := (mul_eq_zero.mp hz).resolve_left (hc k z)
    have hξ := RH.ConnesVSQuad.summable_sq_of_fourierCoeffOn (g k) (hg k) (ξ k) (hcoef k)
    have hU := RH.ConnesVSQuad.hU_of_ne_zero (ξ k) hξ (RH.ConnesVSQuad.ne_zero_of_H3 (ξ k) (H3 k))
    have him : ((σ k : ℂ) * z).im = 0 := by
      by_contra hne
      have hz2 : ∀ j : ℤ, (σ k : ℂ) * z ≠ 2 * Real.pi * j := fun j h => hne (by rw [h]; simp)
      rw [RH.ConnesVSQuad.ftOn01_eq_ftl2 (g k) (hg k) (ξ k) (hcoef k) _ hz2] at h0
      exact hne (RH.ConnesVSQuad.theorem_6_1_weil (hx k) (δ k) (hδ k) (ξ k) hξ (H2 k) (H3 k) (hev k) hU _ h0)
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
    exact (mul_eq_zero.mp him).resolve_left (hσ k)

/-- For `x > 1` and a real vector `v` on `{−N, …, N}`, the quadratic form `v·Q_N v` of the truncated Weil matrix
`qWeil x` is the pairing that gives the Weil form on windows (`weilForm_eq_pairing_convStar`), applied to the trigonometric
polynomial `f = Σ_k v_k U_k` on `[0, log x]`: with `Φ(y) = Re((f* ∗ f)(y) + (f* ∗ f)(−y))`,
`v·Q_N v = ∫₀ᴸ 2cosh(y/2) Φ(y) dy + archPair L Φ + Σ_{n ≤ x} (−Λ(n) n^{−1/2}) Φ(log n)`, `L = log x`. -/
theorem qForm_eq_pairing {x : ℝ} (hx : 1 < x) (N : ℕ) (v : Idx N → ℝ) :
    v ⬝ᵥ trunc (qWeil x) N *ᵥ v =
      (∫ y in (0:ℝ)..Real.log x, 2 * Real.cosh (y / 2) *
          (convStar (fV (Real.log x) v) (fV (Real.log x) v) y
            + convStar (fV (Real.log x) v) (fV (Real.log x) v) (-y)).re)
      + archPair (Real.log x) (fun y => (convStar (fV (Real.log x) v) (fV (Real.log x) v) y
            + convStar (fV (Real.log x) v) (fV (Real.log x) v) (-y)).re)
      + ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, -(Λ n / Real.sqrt (n : ℝ)) *
          (convStar (fV (Real.log x) v) (fV (Real.log x) v) (Real.log (n : ℝ))
            + convStar (fV (Real.log x) v) (fV (Real.log x) v) (-Real.log (n : ℝ))).re := by
  have hL := Real.log_pos hx
  set L := Real.log x with hLdef
  set Φ : ℝ → ℝ := fun y => (convStar (fV L v) (fV L v) y + convStar (fV L v) (fV L v) (-y)).re with hΦ
  have hD : IntervalIntegrable (fun y : ℝ => 2 * Real.cosh (y / 2)) volume 0 L :=
    (by fun_prop : Continuous fun y : ℝ => 2 * Real.cosh (y / 2)).intervalIntegrable 0 _
  have hsplit : qForm (qWeil x) v = qForm (qArch L) v +
      (qForm (qDensity L (fun y => 2 * Real.cosh (y / 2))) v +
        qForm (qDirac L (Finset.Icc 1 ⌊x⌋₊) (fun k => -(Λ k / Real.sqrt k)) (fun k => Real.log k)) v) := by
    rw [← qForm_add, ← qForm_add]
    rfl
  have heq : ∀ y, 0 ≤ y → phiV L v y = Φ y := fun y hy => phiV_eq hL hy v
  rw [dotProduct_trunc, hsplit, qForm_qArch hL, qForm_qDensity hL hD, qForm_qDirac]
  have hpole : (∫ y in (0:ℝ)..L, 2 * Real.cosh (y / 2) * phiV L v y)
      = ∫ y in (0:ℝ)..L, 2 * Real.cosh (y / 2) * Φ y := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hL.le] at hy
    simp only [heq y hy.1]
  have harch : archPair L (phiV L v) = archPair L Φ := by
    unfold archPair
    rw [heq 0 le_rfl]
    congr 2
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hL.le] at hy
    simp only [heq y hy.1]
  have hprimes : (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, -(Λ k / Real.sqrt k) * phiV L v (Real.log k))
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, -(Λ n / Real.sqrt (n : ℝ)) * Φ (Real.log n) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    rw [heq _ (Real.log_nonneg hk1)]
  rw [hpole, harch, hprimes]
  ring

/-- Mathlib's `RiemannHypothesis` follows from the hypotheses of `riemannHypothesis_of_weil_ground_states` with the
gap (H2) and the trial energies (H3) stated for the pairing of the Weil form: for `f = Σ_k v_k U_k` on `[0, log x k]` and
`Φ(y) = Re((f* ∗ f)(y) + (f* ∗ f)(−y))`, the value `∫₀ᴸ 2cosh(y/2) Φ + archPair L Φ + Σ_{n ≤ x k} (−Λ(n) n^{−1/2}) Φ(log n)`
in place of `v·Q_N v`. -/
theorem riemannHypothesis_of_weil_pairing_ground_states (x : ℕ → ℝ) (hx : ∀ k, 1 < x k) (δ : ℕ → ℝ)
    (hδ : ∀ k, 0 < δ k) (g : ℕ → ℝ → ℂ) (hg : ∀ k, MemLp (g k) 2 (volume.restrict (Set.Ioc 0 1)))
    (ξ : ℕ → ℤ → ℝ) (hcoef : ∀ k j, fourierCoeffOn zero_lt_one (g k) j = ξ k j)
    (H2 : ∀ k (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ k i.1) = 0 →
      (lamStar (x k) + δ k) * (v ⬝ᵥ v) ≤
        (∫ y in (0:ℝ)..Real.log (x k), 2 * Real.cosh (y / 2) *
            (convStar (fV (Real.log (x k)) v) (fV (Real.log (x k)) v) y
              + convStar (fV (Real.log (x k)) v) (fV (Real.log (x k)) v) (-y)).re)
        + archPair (Real.log (x k)) (fun y => (convStar (fV (Real.log (x k)) v) (fV (Real.log (x k)) v) y
              + convStar (fV (Real.log (x k)) v) (fV (Real.log (x k)) v) (-y)).re)
        + ∑ n ∈ Finset.Icc 1 ⌊x k⌋₊, -(Λ n / Real.sqrt (n : ℝ)) *
            (convStar (fV (Real.log (x k)) v) (fV (Real.log (x k)) v) (Real.log (n : ℝ))
              + convStar (fV (Real.log (x k)) v) (fV (Real.log (x k)) v) (-Real.log (n : ℝ))).re)
    (H3 : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' j, (extZ u j - ξ k j) ^ 2 < ε ^ 2 ∧
        (∫ y in (0:ℝ)..Real.log (x k), 2 * Real.cosh (y / 2) *
            (convStar (fV (Real.log (x k)) u) (fV (Real.log (x k)) u) y
              + convStar (fV (Real.log (x k)) u) (fV (Real.log (x k)) u) (-y)).re)
        + archPair (Real.log (x k)) (fun y => (convStar (fV (Real.log (x k)) u) (fV (Real.log (x k)) u) y
              + convStar (fV (Real.log (x k)) u) (fV (Real.log (x k)) u) (-y)).re)
        + ∑ n ∈ Finset.Icc 1 ⌊x k⌋₊, -(Λ n / Real.sqrt (n : ℝ)) *
            (convStar (fV (Real.log (x k)) u) (fV (Real.log (x k)) u) (Real.log (n : ℝ))
              + convStar (fV (Real.log (x k)) u) (fV (Real.log (x k)) u) (-Real.log (n : ℝ))).re
          < lamStar (x k) + ε)
    (hev : ∀ k j, ξ k (-j) = ξ k j) (c : ℕ → ℂ → ℂ) (hcd : ∀ k, Differentiable ℂ (c k))
    (hc : ∀ k z, c k z ≠ 0) (σ : ℕ → ℝ) (hσ : ∀ k, σ k ≠ 0)
    (hconv : TendstoLocallyUniformly (fun k z => c k z * ftOn01 (g k) ((σ k : ℂ) * z))
      RH.ConnectLeeYang.xiLine atTop) :
    _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_weil_ground_states x hx δ hδ g hg ξ hcoef (fun k N v hv => ?_)
    (fun k ε hε => ?_) hev c hcd hc σ hσ hconv
  · rw [qForm_eq_pairing (hx k)]
    exact H2 k N v hv
  · obtain ⟨N, u, hu1, hu2, hu3, hu4⟩ := H3 k ε hε
    exact ⟨N, u, hu1, hu2, hu3, by rw [qForm_eq_pairing (hx k)]; exact hu4⟩

/-! ## Photon-free positivity as positivity of the pairing -/

/-- Mathlib's `RiemannHypothesis` holds if and only if, at every integer level `n ≥ 2`, every window `g` of level `n`
with `poleMoment g = 0` has, for `G = g` and `Φ(y) = Re((G* ∗ G)(y) + (G* ∗ G)(−y))`,
`0 ≤ ∫₀ᴸ 2cosh(y/2) Φ(y) dy + archPair L Φ + Σ_{k ≤ n} (−Λ(k) k^{−1/2}) Φ(log k)`, `L = log n`. -/
theorem rh_iff_weilPairing_nonneg :
    _root_.RiemannHypothesis ↔ ∀ n : ℕ, 2 ≤ n → ∀ g : ℝ → ℝ, RH.Thesis.IsWindow (n : ℝ) g →
      RH.Thesis.poleMoment g = 0 →
      0 ≤ (∫ y in (0:ℝ)..Real.log (n : ℝ), 2 * Real.cosh (y / 2) *
          (convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) y
            + convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) (-y)).re)
        + archPair (Real.log (n : ℝ)) (fun y => (convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) y
            + convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) (-y)).re)
        + ∑ k ∈ Finset.Icc 1 ⌊(n : ℝ)⌋₊, -(Λ k / Real.sqrt (k : ℝ)) *
          (convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) (Real.log (k : ℝ))
            + convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) (-Real.log (k : ℝ))).re := by
  rw [← RH.Connections.allLevels_iff_rh]
  refine forall_congr' fun n => imp_congr_right fun hn => forall_congr' fun g =>
    imp_congr_right fun hg => imp_congr_right fun _ => ?_
  have hx : (1 : ℝ) < n := by exact_mod_cast hn
  rw [RH.ConnesVSQuad.weilForm_eq_pairing_convStar hx hg]

/-- Mathlib's `RiemannHypothesis` follows if, at every integer level `n ≥ 4`, every window `g` of level `n` with
`poleMoment g = 0` has, for `G = g` and `Φ(y) = Re((G* ∗ G)(y) + (G* ∗ G)(−y))`,
`0 ≤ ∫₀ᴸ 2cosh(y/2) Φ(y) dy + archPair L Φ + Σ_{k ≤ n} (−Λ(k) k^{−1/2}) Φ(log k)`, `L = log n`. -/
theorem riemannHypothesis_of_weilPairing_nonneg_ge_four
    (h : ∀ n : ℕ, 4 ≤ n → ∀ g : ℝ → ℝ, RH.Thesis.IsWindow (n : ℝ) g → RH.Thesis.poleMoment g = 0 →
      0 ≤ (∫ y in (0:ℝ)..Real.log (n : ℝ), 2 * Real.cosh (y / 2) *
          (convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) y
            + convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) (-y)).re)
        + archPair (Real.log (n : ℝ)) (fun y => (convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) y
            + convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) (-y)).re)
        + ∑ k ∈ Finset.Icc 1 ⌊(n : ℝ)⌋₊, -(Λ k / Real.sqrt (k : ℝ)) *
          (convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) (Real.log (k : ℝ))
            + convStar (fun w => (g w : ℂ)) (fun w => (g w : ℂ)) (-Real.log (k : ℝ))).re) :
    _root_.RiemannHypothesis := by
  refine RH.LevelThree.Band.Wire.riemannHypothesis_of_pfLevel_ge_four fun n hn g hg hpm => ?_
  have hx : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  rw [RH.ConnesVSQuad.weilForm_eq_pairing_convStar hx hg]
  exact h n hn g hg hpm

/-! ## Toeplitz ground states -/

/-- Mathlib's `RiemannHypothesis` follows from Hermitian Toeplitz matrices `T_k = toep (n k) (sym k)` and shifts
`lam k` with `T_k − lam k · 1` positive semidefinite and its kernel the line through `ξ k ≠ 0`, provided
`c k t · P_k(e^{iσ_k t})` (`P_k(z) = Σ_j ξ_k j z^j`, `c k` entire and zero-free, `σ k > 0`) converges locally uniformly
to `xiLine`. -/
theorem rh_of_toeplitz_ground_states (n : ℕ → ℕ) (sym : ℕ → ℤ → ℂ) (lam : ℕ → ℂ)
    (hT : ∀ k, (toep (n k) (sym k) - lam k • (1 : Matrix (Fin (n k + 1)) (Fin (n k + 1)) ℂ)).PosSemidef)
    (ξ : ∀ k, Fin (n k + 1) → ℂ)
    (hξ : ∀ k, (toep (n k) (sym k) - lam k • (1 : Matrix (Fin (n k + 1)) (Fin (n k + 1)) ℂ)) *ᵥ ξ k = 0)
    (hξ0 : ∀ k, ξ k ≠ 0)
    (hker : ∀ k v, (toep (n k) (sym k) - lam k • (1 : Matrix (Fin (n k + 1)) (Fin (n k + 1)) ℂ)) *ᵥ v = 0 →
      ∃ a : ℂ, v = a • ξ k)
    (c : ℕ → ℂ → ℂ) (hcd : ∀ k, Differentiable ℂ (c k)) (σ : ℕ → ℝ) (hσ : ∀ k, 0 < σ k)
    (hc : ∀ k t, c k t ≠ 0)
    (hconv : TendstoLocallyUniformly
      (fun k t => c k t * ∑ j : Fin (n k + 1), ξ k j * (Complex.exp (Complex.I * (σ k : ℂ) * t)) ^ (j : ℕ))
      RH.ConnectLeeYang.xiLine atTop) :
    _root_.RiemannHypothesis := by
  refine RH.ConnectLeeYang.rh_iff_realRooted_approximants.mpr
    ⟨fun k t => c k t * ∑ j : Fin (n k + 1), ξ k j * (Complex.exp (Complex.I * (σ k : ℂ) * t)) ^ (j : ℕ),
      fun k => (hcd k).mul (by fun_prop), fun k t ht => ?_, hconv⟩
  have h0 := (mul_eq_zero.mp ht).resolve_left (hc k t)
  have h1 := RH.ConnesVSQuad.ground_state_roots_on_circle (sym k) (lam k) (hT k) (ξ k) (hξ k) (hξ0 k) (hker k) _ h0
  rw [Complex.norm_exp, Real.exp_eq_one_iff] at h1
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, sub_zero, zero_sub, mul_zero, zero_add, neg_eq_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_left (hσ k).ne'

/-! ## The photon rung -/

/-- Mathlib's `RiemannHypothesis` holds if and only if no `D` with `2 < D < 4` lies in `badRungs`. -/
theorem rh_iff_no_badRung_lt_four :
    _root_.RiemannHypothesis ↔ ∀ D : ℝ, 2 < D → D < 4 → D ∉ RH.FoldOrbits.badRungs := by
  rw [RH.FoldOrbits.rh_iff_no_badRung]
  constructor
  · exact fun h D h2 h4 => h D h2 h4.le
  · intro h D h2 h4
    rcases h4.lt_or_eq with h4 | rfl
    · exact h D h2 h4
    · exact RH.PhotonRow.four_not_mem_badRungs

end RH.ConnesVSQuad.Wire
