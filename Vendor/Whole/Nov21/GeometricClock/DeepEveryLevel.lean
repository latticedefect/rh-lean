-- MOVED from intake/raw/plans_2026-11-21/geometric_clock/DeepEveryLevel.lean@b75b7a677 (whole file, raw).
import Vendor.Nov19.FLTRamanujanLevels import Theorems.Thm_RH_FLTRamanujan_Levels_aeval_ofReal_eq_zero import Theorems.Thm_RH_FLTRamanujan_Levels_ssHeckeMatrixC_apply import Theorems.Thm_RH_FLTRamanujan_Levels_ramanujan_of_normPoly import Theorems.Thm_RH_FLTRamanujan_Levels_lam_sq_le_of_ramanujan import Theorems.Thm_RH_FLTRamanujan_Levels_coe_aeval_lattice import Theorems.Thm_RH_FLTRamanujan_Levels_ramanujan_every_level import Theorems.Thm_RH_FLTRamanujan_Levels_ssHeckeMatrixC_balance import Theorems.Thm_RH_FLTRamanujan_Levels_rh_of_flt_sites import Theorems.Thm_RH_FLTRamanujan_Levels_ssHeckeMatrixC_nonneg import Theorems.Thm_RH_FLTRamanujan_Levels_rh_of_flt_sites_vitali import Theorems.Thm_RH_FLTRamanujan_Levels_flt_site_sq_le_four import Definitions.Def_U64_AlgebraicCurve_Divisor_correspondence_single import Definitions.Def_U64_ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof import Definitions.Def_U64_ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces import Definitions.Def_U64_Def_ModularCurve_PlaceWidthChar import Theorems.Thm_ModularCurve_jWidthChar_of_ne import Theorems.Thm_ModularCurve_jWidthChar_map import Theorems.Thm_ModularCurve_placeWidthChar_eq_div import Theorems.Thm_ModularCurve_jWidthChar_three_of_ne_zero import Theorems.Thm_ModularCurve_placeWidthChar_of_five_le import Theorems.Thm_ModularCurve_jWidthChar_two_of_ne_zero import Theorems.Thm_ModularCurve_jWidthChar_pos import Theorems.Thm_ModularCurve_jWidthChar_three_of_eq_zero import Theorems.Thm_ModularCurve_jWidthChar_of_five_le import Theorems.Thm_ModularCurve_jWidthChar_two_of_eq_zero import Theorems.Thm_ModularCurve_placeWidthChar_of_placeRamificationJ_eq_zero import Theorems.Thm_ModularCurve_jWidthChar_dvd_twelve import Theorems.Thm_ModularCurve_placeWidthChar_of_ne import Theorems.Thm_ModularCurve_jWidthChar_zero_char import Theorems.Thm_ModularCurve_jWidthChar_eq_or import Definitions.Def_U64_ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime import Definitions.Def_U64_ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime import Theorems.Thm_RHIntake_BrandtRamanujan_brandt_ramanujan_of_flt import Theorems.Thm_RHIntake_BrandtRamanujan_eigen_reindex import Theorems.Thm_RHIntake_BrandtRamanujan_weil_jZero_of_flt import Definitions.Def_U64_ModularCurve_heckeBetaCIntegral_unconditional import Definitions.Def_U64_ModularCurve_heckeAlphaCIntegral_unconditional import Definitions.Def_U64_ModularCurve_kroneckerCongruence import Definitions.Def_U64_ModularCurve_ssPlaces_finite import Definitions.Def_U64_ValuationSubring_algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat import Definitions.Def_U64_ValuationSubring_isAlgClosed_residueField_of_isAlgClosed import Definitions.Def_U64_ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure import Definitions.Def_U64_ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull import Definitions.Def_U64_ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd import Definitions.Def_U64_ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero import Definitions.Def_U64_ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt import Definitions.Def_U64_ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt import Definitions.Def_U64_ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar import Definitions.Def_U64_ModularCurve_frobeniusQuadratic_JZero import Definitions.Def_U64_ModularCurve_heckeOperatorsCommuteBar import Definitions.Def_U64_ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC import Definitions.Def_U64_CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring import Definitions.Def_U64_WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder import Definitions.Def_U64_RamanujanOfToric import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_eq_zero_of_eigen import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_normPoly import Theorems.Thm_RHIntake_BrandtRamanujan_norm_le_of_aeval_normPoly_eq_zero import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_mul_sub_eq_zero import Theorems.Thm_RHIntake_BrandtRamanujan_norm_eq_sqrt_of_mul import Theorems.Thm_RHIntake_BrandtRamanujan_eq_conj_iff_norm_eq_sqrt import Theorems.Thm_RHIntake_BrandtRamanujan_eval₂_normPoly import Theorems.Thm_RHIntake_BrandtRamanujan_pow_eq_ac import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_apply_eq_sum import Theorems.Thm_RHIntake_BrandtRamanujan_ramanujan_of_toric import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_intertwine import Theorems.Thm_RHIntake_BrandtRamanujan_dvd_of_forall_hom import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_normPoly_of_commute import Theorems.Thm_RHIntake_BrandtRamanujan_eq_zero_of_forall_pow_dvd import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_normPoly_eq_zero_of_torsion import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_eq_of_eqOn_torsion import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_eq_normA_normC import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_eq_zero_on_lattice import Theorems.Thm_RHIntake_BrandtRamanujan_inv_eq_conj_iff_norm_eq_one import Definitions.Def_U64_RamanujanFromWeil import Theorems.Thm_RH_FLTRamanujan_commute_of_es import Theorems.Thm_RH_FLTRamanujan_ramanujan_of_eichlerShimura_weil import Theorems.Thm_RH_FLTRamanujan_realPoly_root import Theorems.Thm_RH_FLTRamanujan_aeval_map_int import Theorems.Thm_RH_FLTRamanujan_real_kill_of_int_kill import Theorems.Thm_RH_FLTRamanujan_repr_pow_apply import Theorems.Thm_RH_FLTRamanujan_ramanujan_of_weil import Theorems.Thm_RH_FLTRamanujan_commute_aeval import Theorems.Thm_RH_FLTRamanujan_familyOf_ramanujan import Theorems.Thm_RH_FLTRamanujan_aeval_toEuclideanLin_apply import Theorems.Thm_RH_FLTRamanujan_realPoly_aeval_eq_zero import Theorems.Thm_RH_FLTRamanujan_familyOf_kill import Theorems.Thm_RH_FLTRamanujan_ramanujan_of_aeval import Theorems.Thm_RH_FLTRamanujan_conj_pow_eq import Theorems.Thm_RH_FLTRamanujan_exists_hom_ne_zero import Theorems.Thm_RH_FLTRamanujan_norm_sq_le_of_aeval_eq_zero import Theorems.Thm_RH_FLTRamanujan_conj_aeval_eq import Theorems.Thm_RH_FLTRamanujan_pow_toEuclideanLin_apply import Theorems.Thm_RH_FLTRamanujan_repr_aeval_apply import Definitions.Def_U64_LatticeClasses import Theorems.Thm_YangMills_Walk_sqLoss_step_le import Theorems.Thm_YangMills_sum_sq_diag import Theorems.Thm_YangMills_level167_three_sqLoss import Theorems.Thm_YangMills_level167_two_sqLoss import Theorems.Thm_YangMills_cert167N3_pos import Theorems.Thm_YangMills_HalfStepFamily_ramanujan_of_certificate import Theorems.Thm_YangMills_Walk_loss_add_const import Theorems.Thm_YangMills_Walk_wsum_add_const import Theorems.Thm_YangMills_HalfStepFamily_r_sq import Theorems.Thm_YangMills_Walk_dissipation_ge import Theorems.Thm_YangMills_level11_three_sqLoss import Theorems.Thm_YangMills_HalfStepFamily_kappa_le_one import Theorems.Thm_YangMills_Walk_ip_sq_le import Theorems.Thm_YangMills_Walk_gap_form_of_sq import Theorems.Thm_YangMills_level167_two_dissipation import Theorems.Thm_YangMills_level11_three_ramanujan import Theorems.Thm_YangMills_HalfStepFamily_kappa_nonneg import Theorems.Thm_YangMills_cert167a3_nonneg import Theorems.Thm_YangMills_sum_sq_linear import Theorems.Thm_YangMills_Walk_sqLoss_iterate_le import Theorems.Thm_YangMills_level167_three_ramanujan import Theorems.Thm_YangMills_HalfStepFamily_contracts import Theorems.Thm_YangMills_cert167a_nonneg import Theorems.Thm_YangMills_Walk_ip_self_nonneg import Theorems.Thm_YangMills_cert167N_pos import Theorems.Thm_YangMills_level167_two_ramanujan import Theorems.Thm_YangMills_Walk_ip_step_left import Theorems.Thm_YangMills_HalfStepFamily_sqLoss_step_le import Theorems.Thm_YangMills_HalfStepFamily_poincare import Theorems.Thm_YangMills_HalfStepFamily_sqLoss_iterate_le import Theorems.Thm_YangMills_HalfStepFamily_dissipation_ge import Theorems.Thm_YangMills_cert167_three_entry import Theorems.Thm_YangMills_HalfStepFamily_one_sub_r import Theorems.Thm_YangMills_sq_linear import Theorems.Thm_YangMills_level11_two_ramanujan import Theorems.Thm_YangMills_level167_three_dissipation import Theorems.Thm_YangMills_oneClass_ramanujan import Theorems.Thm_YangMills_level11_two_sqLoss import Theorems.Thm_YangMills_HalfStepFamily_r_nonneg import Theorems.Thm_YangMills_qf_comb import Theorems.Thm_YangMills_Walk_poincare import Theorems.Thm_YangMills_Walk_ip_add_const import Theorems.Thm_YangMills_cert167_entry import Theorems.Thm_YangMills_Walk_wsum_step import Theorems.Thm_YangMills_Walk_sqLoss_add_const import Theorems.Thm_YangMills_Walk_total_pos import Theorems.Thm_YangMills_Walk_step_add_const import Definitions.Def_U64_WalkEntropy import Theorems.Thm_YangMills_Walk_hasDerivAt_R import Theorems.Thm_YangMills_Walk_dissipation_nonneg import Theorems.Thm_YangMills_Walk_sum_c_col import Theorems.Thm_YangMills_Walk_sum_c_row import Theorems.Thm_YangMills_Walk_c_nonneg import Theorems.Thm_YangMills_Walk_log_sub_log_sq_le import Theorems.Thm_YangMills_Walk_loss_nonneg import Theorems.Thm_YangMills_Walk_loss_log_le_dissipation import Theorems.Thm_YangMills_Walk_sum_rate_eq_dissipation import Theorems.Thm_YangMills_Walk_c_symm import Theorems.Thm_YangMills_Walk_R_step_le import Theorems.Thm_YangMills_Walk_loss_eq
import Vendor.Whole.Nov21.GeometricClock.GeometricClock

/-!
# DeepEveryLevel: deep RH at every prime level, from the FLT tree's geometry

Tom, 2026-11-21: "use geometry".

At every prime level `p`, every Hecke prime `ℓ ≠ p` and every eigenvector of the supersingular Hecke matrix `B(ℓ)` off the
constants, the record's `RH.FLTRamanujan.Levels.ramanujan_every_level` (twenty FLT statements as hypotheses: the curve's
geometry, Eichler–Shimura and Weil) and `lam_sq_le_of_ramanujan` give `λ² ≤ 4ℓ`. Then `RH.GeometricClock.level_deepRH` applies:
the eigenvalue's clock sum `Σ_x (a^x + b^x) u^x / x` converges at every point `u` of the critical circle `|u| = ℓ^{−½}` that is
not one of its two zeros (`deepRH_every_level`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

open ModularCurve CerednikDrinfeld Polynomial
open scoped Matrix
open Filter Topology

namespace RH.DeepEveryLevel

open RH.GeometricClock

open RHIntake.FLTInputs in
/-- **Deep RH at every prime level, every Hecke prime.** For an eigenvector `v ≠ 0` (mass-zero) of `B(ℓ)` at the prime level
`p` with eigenvalue `λ`, and a point `u` with `|u| = ℓ^{−½}` that is not a zero of its Euler factor (`a u ≠ 1`, `b u ≠ 1`),
the clock sum `Σ_x (a^x + b^x) u^x / x` converges, given the twenty FLT statements of `ramanujan_every_level`. -/
theorem deepRH_every_level
    (hToric : ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC)
    (hComm : ModularCurve_heckeOperatorsCommuteBar)
    (hES : ModularCurve_frobeniusQuadratic_JZero)
    (hSMul : ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar)
    (hWeil : ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt.{0})
    (hRedSmul : ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt)
    (hRedInj : ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero)
    (hRedIn : ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd)
    (hField : ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull)
    (hFrob : ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure)
    (hAlgCl : ValuationSubring_isAlgClosed_residueField_of_isAlgClosed.{0})
    (hKr : ModularCurve_kroneckerCongruence)
    (hα : ModularCurve_heckeAlphaCIntegral_unconditional.{0})
    (hβ : ModularCurve_heckeBetaCIntegral_unconditional.{0})
    (hCorr : AlgebraicCurve_Divisor_correspondence_single.{0, 0, 0})
    (hWcomm : ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime.{0})
    (hWexch : ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime.{0})
    (hWpos : ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces.{0})
    (hPD : ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof.{0})
    (p : ℕ) (hp : p.Prime)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (v : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ) (lam : ℝ)
    (hv : ∀ a, ∑ b, (ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ (hα _ 1 ℓ) (hβ _ 1 ℓ) b a : ℝ) * v b =
      lam * v a)
    (hperp : ∑ a, v a / (placeWidthChar p 1 a.1 : ℝ) = 0) (hne : v ≠ 0)
    {u : ℂ} (hu : ‖u‖ = (Real.sqrt ((ℓ : ℕ) : ℝ))⁻¹)
    (hAu : satA lam ((ℓ : ℕ) : ℝ) * u ≠ 1) (hBu : satB lam ((ℓ : ℕ) : ℝ) * u ≠ 1) :
    ∃ L : ℂ, Tendsto (levelClockSum ({()} : Finset Unit) (fun _ => lam) ((ℓ : ℕ) : ℝ) u) atTop (𝓝 L) := by
  obtain ⟨Fm, hq, hcount, hmass, hram⟩ := RH.FLTRamanujan.Levels.ramanujan_every_level hToric hComm hES hSMul hWeil
    hRedSmul hRedInj hRedIn hField hFrob hAlgCl hKr hα hβ hCorr hWcomm hWexch hWpos hPD p hp A hA ℓ hℓp
    (hα _ 1 ℓ) (hβ _ 1 ℓ)
  have hlam : lam ^ 2 ≤ 4 * ((ℓ : ℕ) : ℝ) := by
    have h := RH.FLTRamanujan.Levels.lam_sq_le_of_ramanujan Fm hram v lam
      (fun a => by
        rw [← hv a]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [show ((Fm.count a b : ℕ) : ℝ) = ((Fm.count a b : ℤ) : ℝ) by push_cast; rfl, hcount])
      (by rw [← hperp]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [hmass]; ring)
      hne
    rw [hq] at h
    exact h
  exact level_deepRH ({()} : Finset Unit) (fun _ => lam) (by exact_mod_cast ℓ.2.pos) (fun _ _ => hlam) hu
    (fun _ _ => hAu) (fun _ _ => hBu)

end RH.DeepEveryLevel
