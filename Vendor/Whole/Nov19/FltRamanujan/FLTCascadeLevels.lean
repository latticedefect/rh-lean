-- MOVED from intake/raw/plans_2026-11-19/flt_ramanujan/FLTCascadeLevels.lean@b75b7a677 (whole file, raw).
import Vendor.Nov19.FLTRamanujanLevels import Theorems.Thm_RH_FLTRamanujan_Levels_aeval_ofReal_eq_zero import Theorems.Thm_RH_FLTRamanujan_Levels_ssHeckeMatrixC_apply import Theorems.Thm_RH_FLTRamanujan_Levels_ramanujan_of_normPoly import Theorems.Thm_RH_FLTRamanujan_Levels_lam_sq_le_of_ramanujan import Theorems.Thm_RH_FLTRamanujan_Levels_coe_aeval_lattice import Theorems.Thm_RH_FLTRamanujan_Levels_ramanujan_every_level import Theorems.Thm_RH_FLTRamanujan_Levels_ssHeckeMatrixC_balance import Theorems.Thm_RH_FLTRamanujan_Levels_rh_of_flt_sites import Theorems.Thm_RH_FLTRamanujan_Levels_ssHeckeMatrixC_nonneg import Theorems.Thm_RH_FLTRamanujan_Levels_rh_of_flt_sites_vitali import Theorems.Thm_RH_FLTRamanujan_Levels_flt_site_sq_le_four import Definitions.Def_U64_AlgebraicCurve_Divisor_correspondence_single import Definitions.Def_U64_ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof import Definitions.Def_U64_ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces import Definitions.Def_U64_Def_ModularCurve_PlaceWidthChar import Theorems.Thm_ModularCurve_jWidthChar_of_ne import Theorems.Thm_ModularCurve_jWidthChar_map import Theorems.Thm_ModularCurve_placeWidthChar_eq_div import Theorems.Thm_ModularCurve_jWidthChar_three_of_ne_zero import Theorems.Thm_ModularCurve_placeWidthChar_of_five_le import Theorems.Thm_ModularCurve_jWidthChar_two_of_ne_zero import Theorems.Thm_ModularCurve_jWidthChar_pos import Theorems.Thm_ModularCurve_jWidthChar_three_of_eq_zero import Theorems.Thm_ModularCurve_jWidthChar_of_five_le import Theorems.Thm_ModularCurve_jWidthChar_two_of_eq_zero import Theorems.Thm_ModularCurve_placeWidthChar_of_placeRamificationJ_eq_zero import Theorems.Thm_ModularCurve_jWidthChar_dvd_twelve import Theorems.Thm_ModularCurve_placeWidthChar_of_ne import Theorems.Thm_ModularCurve_jWidthChar_zero_char import Theorems.Thm_ModularCurve_jWidthChar_eq_or import Definitions.Def_U64_ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime import Definitions.Def_U64_ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime import Theorems.Thm_RHIntake_BrandtRamanujan_brandt_ramanujan_of_flt import Theorems.Thm_RHIntake_BrandtRamanujan_eigen_reindex import Theorems.Thm_RHIntake_BrandtRamanujan_weil_jZero_of_flt import Definitions.Def_U64_ModularCurve_heckeBetaCIntegral_unconditional import Definitions.Def_U64_ModularCurve_heckeAlphaCIntegral_unconditional import Definitions.Def_U64_ModularCurve_kroneckerCongruence import Definitions.Def_U64_ModularCurve_ssPlaces_finite import Definitions.Def_U64_ValuationSubring_algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat import Definitions.Def_U64_ValuationSubring_isAlgClosed_residueField_of_isAlgClosed import Definitions.Def_U64_ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure import Definitions.Def_U64_ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull import Definitions.Def_U64_ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd import Definitions.Def_U64_ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero import Definitions.Def_U64_ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt import Definitions.Def_U64_ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt import Definitions.Def_U64_ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar import Definitions.Def_U64_ModularCurve_frobeniusQuadratic_JZero import Definitions.Def_U64_ModularCurve_heckeOperatorsCommuteBar import Definitions.Def_U64_ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC import Definitions.Def_U64_CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring import Definitions.Def_U64_WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder import Definitions.Def_U64_RamanujanOfToric import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_eq_zero_of_eigen import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_normPoly import Theorems.Thm_RHIntake_BrandtRamanujan_norm_le_of_aeval_normPoly_eq_zero import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_mul_sub_eq_zero import Theorems.Thm_RHIntake_BrandtRamanujan_norm_eq_sqrt_of_mul import Theorems.Thm_RHIntake_BrandtRamanujan_eq_conj_iff_norm_eq_sqrt import Theorems.Thm_RHIntake_BrandtRamanujan_eval₂_normPoly import Theorems.Thm_RHIntake_BrandtRamanujan_pow_eq_ac import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_apply_eq_sum import Theorems.Thm_RHIntake_BrandtRamanujan_ramanujan_of_toric import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_intertwine import Theorems.Thm_RHIntake_BrandtRamanujan_dvd_of_forall_hom import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_normPoly_of_commute import Theorems.Thm_RHIntake_BrandtRamanujan_eq_zero_of_forall_pow_dvd import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_normPoly_eq_zero_of_torsion import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_eq_of_eqOn_torsion import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_eq_normA_normC import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_eq_zero_on_lattice import Theorems.Thm_RHIntake_BrandtRamanujan_inv_eq_conj_iff_norm_eq_one import Definitions.Def_U64_RamanujanFromWeil import Theorems.Thm_RH_FLTRamanujan_commute_of_es import Theorems.Thm_RH_FLTRamanujan_ramanujan_of_eichlerShimura_weil import Theorems.Thm_RH_FLTRamanujan_realPoly_root import Theorems.Thm_RH_FLTRamanujan_aeval_map_int import Theorems.Thm_RH_FLTRamanujan_real_kill_of_int_kill import Theorems.Thm_RH_FLTRamanujan_repr_pow_apply import Theorems.Thm_RH_FLTRamanujan_ramanujan_of_weil import Theorems.Thm_RH_FLTRamanujan_commute_aeval import Theorems.Thm_RH_FLTRamanujan_familyOf_ramanujan import Theorems.Thm_RH_FLTRamanujan_aeval_toEuclideanLin_apply import Theorems.Thm_RH_FLTRamanujan_realPoly_aeval_eq_zero import Theorems.Thm_RH_FLTRamanujan_familyOf_kill import Theorems.Thm_RH_FLTRamanujan_ramanujan_of_aeval import Theorems.Thm_RH_FLTRamanujan_conj_pow_eq import Theorems.Thm_RH_FLTRamanujan_exists_hom_ne_zero import Theorems.Thm_RH_FLTRamanujan_norm_sq_le_of_aeval_eq_zero import Theorems.Thm_RH_FLTRamanujan_conj_aeval_eq import Theorems.Thm_RH_FLTRamanujan_pow_toEuclideanLin_apply import Theorems.Thm_RH_FLTRamanujan_repr_aeval_apply import Definitions.Def_U64_LatticeClasses import Theorems.Thm_YangMills_Walk_sqLoss_step_le import Theorems.Thm_YangMills_sum_sq_diag import Theorems.Thm_YangMills_level167_three_sqLoss import Theorems.Thm_YangMills_level167_two_sqLoss import Theorems.Thm_YangMills_cert167N3_pos import Theorems.Thm_YangMills_HalfStepFamily_ramanujan_of_certificate import Theorems.Thm_YangMills_Walk_loss_add_const import Theorems.Thm_YangMills_Walk_wsum_add_const import Theorems.Thm_YangMills_HalfStepFamily_r_sq import Theorems.Thm_YangMills_Walk_dissipation_ge import Theorems.Thm_YangMills_level11_three_sqLoss import Theorems.Thm_YangMills_HalfStepFamily_kappa_le_one import Theorems.Thm_YangMills_Walk_ip_sq_le import Theorems.Thm_YangMills_Walk_gap_form_of_sq import Theorems.Thm_YangMills_level167_two_dissipation import Theorems.Thm_YangMills_level11_three_ramanujan import Theorems.Thm_YangMills_HalfStepFamily_kappa_nonneg import Theorems.Thm_YangMills_cert167a3_nonneg import Theorems.Thm_YangMills_sum_sq_linear import Theorems.Thm_YangMills_Walk_sqLoss_iterate_le import Theorems.Thm_YangMills_level167_three_ramanujan import Theorems.Thm_YangMills_HalfStepFamily_contracts import Theorems.Thm_YangMills_cert167a_nonneg import Theorems.Thm_YangMills_Walk_ip_self_nonneg import Theorems.Thm_YangMills_cert167N_pos import Theorems.Thm_YangMills_level167_two_ramanujan import Theorems.Thm_YangMills_Walk_ip_step_left import Theorems.Thm_YangMills_HalfStepFamily_sqLoss_step_le import Theorems.Thm_YangMills_HalfStepFamily_poincare import Theorems.Thm_YangMills_HalfStepFamily_sqLoss_iterate_le import Theorems.Thm_YangMills_HalfStepFamily_dissipation_ge import Theorems.Thm_YangMills_cert167_three_entry import Theorems.Thm_YangMills_HalfStepFamily_one_sub_r import Theorems.Thm_YangMills_sq_linear import Theorems.Thm_YangMills_level11_two_ramanujan import Theorems.Thm_YangMills_level167_three_dissipation import Theorems.Thm_YangMills_oneClass_ramanujan import Theorems.Thm_YangMills_level11_two_sqLoss import Theorems.Thm_YangMills_HalfStepFamily_r_nonneg import Theorems.Thm_YangMills_qf_comb import Theorems.Thm_YangMills_Walk_poincare import Theorems.Thm_YangMills_Walk_ip_add_const import Theorems.Thm_YangMills_cert167_entry import Theorems.Thm_YangMills_Walk_wsum_step import Theorems.Thm_YangMills_Walk_sqLoss_add_const import Theorems.Thm_YangMills_Walk_total_pos import Theorems.Thm_YangMills_Walk_step_add_const import Definitions.Def_U64_WalkEntropy import Theorems.Thm_YangMills_Walk_hasDerivAt_R import Theorems.Thm_YangMills_Walk_dissipation_nonneg import Theorems.Thm_YangMills_Walk_sum_c_col import Theorems.Thm_YangMills_Walk_sum_c_row import Theorems.Thm_YangMills_Walk_c_nonneg import Theorems.Thm_YangMills_Walk_log_sub_log_sq_le import Theorems.Thm_YangMills_Walk_loss_nonneg import Theorems.Thm_YangMills_Walk_loss_log_le_dissipation import Theorems.Thm_YangMills_Walk_sum_rate_eq_dissipation import Theorems.Thm_YangMills_Walk_c_symm import Theorems.Thm_YangMills_Walk_R_step_le import Theorems.Thm_YangMills_Walk_loss_eq
import Vendor.Whole.Nov19.FltRamanujan.ModularCurve_ssPlaces_nonempty
import Definitions.Def_RH_Tower_EsTower
import Vendor.Whole.Nov03.DoorWiden
import Vendor.Whole.Nov16.RicciHorth

/-!
# Cascade levels at every odd prime from the FLT tree, and the Brandt–Banach doors on them (2026-11-19)

The Brandt–Banach doors (`RH.Plans.DoorWiden.rh_of_brandt_banach`, `RH.RicciHorth.rh_of_brandt_banach_heckeClip`) take
a sequence of `RH.CascadeBridge.CascadeLevel`s; the record builds them from certified Brandt matrices
(`RH.FillM8.BrandtCert.cascadeLevel`, through `RH.EsTower.LevelData.toCascadeLevel`, whose `hodge` is Perron–Frobenius).
Here the level at an odd prime `p` is built the same way from FLT's supersingular Hecke matrix `B(2)` on the supersingular
places mod `p`, with masses `1/placeWidthChar`, given eleven FLT statements as hypotheses (`FLTLevelInputs`). No Ramanujan
bound enters: the level needs nonnegative entries, column sums `3`, the width-weighted symmetry and positive widths.

* `ssHeckeMatrixC_col_sum`: the column sums of `B(ℓ)` are `ℓ + 1` (FLT's toric part).
* `fltBrandtFacts`, `fltLevelData`, `fltLevel`: the level-`p` data and cascade level (`fr` the identity, one Hecke prime `2`).
* `photonPerp`, `photonPerp_orth`: the projection orthogonal to the photon in a level's form.
* `rh_of_flt_banach`: the Brandt–Banach door on the FLT levels, its vectors projected off the photon; open input `hbanach`.
* `rh_of_flt_banach_heckeClip`: the same with the vectors clipped by each level's Hecke flow at `2`; open input `hbanach`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

open ModularCurve Polynomial
open scoped Matrix

namespace RH.FLTRamanujan.Levels

open RHIntake.FLTInputs in
/-- The eleven statements of the FLT tree the cascade levels are built from, as one hypothesis: the toric part of `J₀(p)`
at `p` and Kronecker's congruence (column sums), the two degeneracy maps integral, algebraically closed residue fields,
the correspondence on a point, the two width statements (the weighted symmetry), positive widths, principal divisors
on the degeneracy curve, and a supersingular place. On the proof path: the inputs of `fltLevel`. -/
structure FLTLevelInputs : Prop where
  toric : ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC
  kr : ModularCurve_kroneckerCongruence
  alpha : ModularCurve_heckeAlphaCIntegral_unconditional.{0}
  beta : ModularCurve_heckeBetaCIntegral_unconditional.{0}
  algCl : ValuationSubring_isAlgClosed_residueField_of_isAlgClosed.{0}
  corr : AlgebraicCurve_Divisor_correspondence_single.{0, 0, 0}
  wcomm : ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime.{0}
  wexch : ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime.{0}
  wpos : ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces.{0}
  pd : ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof.{0}
  nonempty : ModularCurve_ssPlaces_nonempty.{0}

open RHIntake.FLTInputs in
/-- The column sums of the supersingular Hecke matrix `B(ℓ)` at level one over the residue field of `A` (over `p`) are
`ℓ + 1` for every prime `ℓ ≠ p`, given FLT's toric part of `J₀(p)`, Kronecker's congruence and the two legs integral.
On the proof path: the row sums `ℓ + 1` of the level data. -/
theorem ssHeckeMatrixC_col_sum
    (hToric : ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC)
    (hKr : ModularCurve_kroneckerCongruence)
    (hα : ModularCurve_heckeAlphaCIntegral_unconditional.{0})
    (hβ : ModularCurve_heckeBetaCIntegral_unconditional.{0})
    (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) [NeZero ℓ]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (i : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))) :
    ∑ j, ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc j i = (ℓ : ℤ) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : CharP (IsLocalRing.ResidueField A) p := ValuationSubring.charP_residueField_of_liesOverPrime_def hp hA
  have hℓp' : ¬ ℓ ∣ p := fun h => hℓp ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp h)
  have hlegs : ∀ (m : ℕ) [NeZero m], (heckeAlphaC (IsLocalRing.ResidueField A) 1 m).toRingHom.IsIntegral ∧
      (heckeBetaC (IsLocalRing.ResidueField A) 1 m).toRingHom.IsIntegral :=
    fun m _ => ⟨hα (IsLocalRing.ResidueField A) 1 m, hβ (IsLocalRing.ResidueField A) 1 m⟩
  obtain ⟨data⟩ := ModularCurve.nonempty_modularPolynomialData p
  have hKr' := hKr p data
  let := heckeModuleBar p
  obtain ⟨n, hcol, ε, hε, hn⟩ := hToric p 1 p (one_mul p).symm hp.not_dvd_one A hA data hKr' hlegs
  have hfam : ssHeckeFamilyC p (IsLocalRing.ResidueField A) 1 data hKr' hlegs ⟨ℓ, hℓ⟩ =
      ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc := by
    simp only [ssHeckeFamilyC]
    rw [if_neg hℓp]
  have h := hcol ⟨ℓ, hℓ⟩ i
  rw [hn ⟨ℓ, hℓ⟩ hℓp', hfam] at h
  simpa only [Matrix.transpose_apply] using h

/-- The supersingular Hecke matrix `B(2)ᵀ` at level one over the residue field of `A`, over `ℝ`: the Brandt matrix of
the level data. -/
noncomputable def fltB (I : FLTLevelInputs) (p : ℕ) (A : ValuationSubring (AlgebraicClosure ℚ))
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] :
    Matrix ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) ℝ :=
  ((ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 2 (I.alpha _ 1 2) (I.beta _ 1 2)).map (Int.cast : ℤ → ℝ))ᵀ

/-- At an odd prime `p`, the masses `1/placeWidthChar` and the matrix `B(2)ᵀ` on the supersingular places satisfy the
Brandt facts at the one Hecke prime `2`: positive masses, nonnegative entries, row sums `3`, mass-weighted symmetry.
On the proof path: the `facts` of `fltLevelData`. -/
theorem fltBrandtFacts (I : FLTLevelInputs) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] :
    RH.EsTower.BrandtFacts p (fun i : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) => 1 / (placeWidthChar p 1 i.1 : ℝ))
      (fun _ => fltB I p A) {2} := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (IsLocalRing.ResidueField A) p := ValuationSubring.charP_residueField_of_liesOverPrime_def hp hA
  have : IsAlgClosed (IsLocalRing.ResidueField A) := I.algCl A
  have h2p : (2 : ℕ) ≠ p := fun h => hp2 h.symm
  have h2κ : ((2 : ℕ) : IsLocalRing.ResidueField A) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff _ p] at h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have := I.pd (IsLocalRing.ResidueField A) 1 2 (by simp) h2κ
  have hw : ∀ i : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)), (0 : ℝ) < placeWidthChar p 1 i.1 := fun i => by
    have := I.wpos hp.not_dvd_one i.2
    exact_mod_cast this
  refine ⟨hp, fun ℓ hℓ => ?_, fun i => one_div_pos.mpr (hw i), fun ℓ _ i j => ?_, fun ℓ hℓ i => ?_,
    fun ℓ _ i j => ?_⟩
  · rw [Set.mem_singleton_iff.mp hℓ]
    exact ⟨Nat.prime_two, h2p⟩
  · simp only [fltB, Matrix.transpose_apply, Matrix.map_apply]
    exact_mod_cast ssHeckeMatrixC_nonneg p 1 2 _ _ j i
  · rw [Set.mem_singleton_iff.mp hℓ]
    have h := ssHeckeMatrixC_col_sum I.toric I.kr I.alpha I.beta p hp A hA 2 Nat.prime_two h2p
      (I.alpha _ 1 2) (I.beta _ 1 2) i
    simp only [fltB, Matrix.transpose_apply, Matrix.map_apply]
    have h' : ((∑ j, ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 2 (I.alpha _ 1 2) (I.beta _ 1 2) j i : ℤ) : ℝ) =
        ((2 : ℕ) : ℝ) + 1 := by
      rw [h]; push_cast; ring
    push_cast at h'
    exact h'
  · have hb := ssHeckeMatrixC_balance I.corr I.wcomm I.wexch p 2 Nat.prime_two h2p (I.alpha _ 1 2) (I.beta _ 1 2) j i
    have hb' : (placeWidthChar p 1 j.1 : ℝ) *
          (ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 2 (I.alpha _ 1 2) (I.beta _ 1 2) j i : ℝ) =
        (placeWidthChar p 1 i.1 : ℝ) *
          (ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 2 (I.alpha _ 1 2) (I.beta _ 1 2) i j : ℝ) := by
      exact_mod_cast hb
    simp only [fltB, Matrix.transpose_apply, Matrix.map_apply]
    have hi := (hw i).ne'
    have hj := (hw j).ne'
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul, div_eq_div_iff hi hj]
    linarith [hb']

/-- The level data at an odd prime `p` from the FLT tree: the supersingular places mod `p`, masses `1/placeWidthChar`,
the one Hecke prime `2` with matrix `B(2)ᵀ`, and `fr` the identity. On the proof path: the level `fltLevel` is built
from it as the record builds its certified levels. -/
noncomputable def fltLevelData (I : FLTLevelInputs) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] :
    RH.EsTower.LevelData ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) where
  q := p
  m := fun i => 1 / (placeWidthChar p 1 i.1 : ℝ)
  B := fun _ => fltB I p A
  primes := {2}
  ℓ₀ := 2
  ℓ₀_mem := Set.mem_singleton 2
  facts := fltBrandtFacts I p hp hp2 A hA
  fr := id
  fr_invol := fun _ => rfl
  m_fr := fun _ => rfl
  B_fr := fun _ _ _ _ => rfl
  B_comm := fun _ _ => rfl

/-- The cascade level at an odd prime `p` from the FLT tree: `RH.EsTower.LevelData.toCascadeLevel` of `fltLevelData`
(its `hodge` by Perron–Frobenius), on the supersingular places, which are not empty. On the proof path: the levels `L k`
of the Brandt–Banach doors, at every odd prime instead of the certified ones. -/
noncomputable def fltLevel (I : FLTLevelInputs) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] : RH.CascadeBridge.CascadeLevel :=
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP (IsLocalRing.ResidueField A) p := ValuationSubring.charP_residueField_of_liesOverPrime_def hp hA
  haveI : IsAlgClosed (IsLocalRing.ResidueField A) := I.algCl A
  haveI : Nonempty ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) :=
    (I.nonempty p 1 hp.not_dvd_one (IsLocalRing.ResidueField A)).to_subtype
  (fltLevelData I p hp hp2 A hA).toCascadeLevel

/-- The projection of a vector of a cascade level orthogonal to its photon in the level's form:
`a − (B(a, H) / B(H, H)) H`. -/
noncomputable def photonPerp (L : RH.CascadeBridge.CascadeLevel) (a : L.V) : L.V :=
  a - (L.B a L.H / L.B L.H L.H) • L.H

/-- The projection is orthogonal to the photon: `B(photonPerp a, H) = 0`. On the proof path: the `horth` of the
Brandt–Banach door, met by every projected vector. -/
theorem photonPerp_orth (L : RH.CascadeBridge.CascadeLevel) (a : L.V) : L.B (photonPerp L a) L.H = 0 := by
  rw [photonPerp, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    div_mul_cancel₀ _ L.pos.ne', sub_self]

/-- **Door: the Brandt–Banach widening on the FLT levels at every odd prime.** For odd primes `p k`, valuation rings
`A k` over them, and vectors `a n k g` of the level at `p k`, projected off the photon: if for every `n ≥ 2` and every
pole-free window `g` of level `n + 1` there is `κ ∈ [0, 1)` with
`|−B_{k+1}(U, U) − weilForm n g| ≤ κ |−B_k(U, U) − weilForm n g|` at every `k`, then `RiemannHypothesis`, given the
eleven FLT statements of `FLTLevelInputs`. On the proof path: `RH.Plans.DoorWiden.rh_of_brandt_banach` with its levels
the FLT levels and its `horth` met by the projection; the contraction `hbanach` is the open input, as there. -/
theorem rh_of_flt_banach (I : FLTLevelInputs) (p : ℕ → ℕ) (hp : ∀ k, (p k).Prime) (hp2 : ∀ k, p k ≠ 2)
    (A : ℕ → ValuationSubring (AlgebraicClosure ℚ)) (hA : ∀ k, (A k).LiesOverPrime (p k))
    [∀ k, DecidableEq (IsLocalRing.ResidueField (A k))]
    [∀ k, Fintype ↥(ssPlaces (p k) 1 (IsLocalRing.ResidueField (A k)))]
    [∀ k, DecidableEq ↥(ssPlaces (p k) 1 (IsLocalRing.ResidueField (A k)))]
    (a : ℕ → ∀ k : ℕ, (ℝ → ℝ) → (fltLevel I (p k) (hp k) (hp2 k) (A k) (hA k)).V)
    (hbanach : ∀ n : ℕ, 2 ≤ n → ∀ g : ℝ → ℝ, RH.Thesis.IsWindow ((n : ℝ) + 1) g → RH.Thesis.poleMoment g = 0 →
      ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧ ∀ k,
        |(-(fltLevel I (p (k + 1)) (hp (k + 1)) (hp2 (k + 1)) (A (k + 1)) (hA (k + 1))).B
              (photonPerp _ (a n (k + 1) g)) (photonPerp _ (a n (k + 1) g))) - RH.Thesis.weilForm (n : ℝ) g|
          ≤ κ * |(-(fltLevel I (p k) (hp k) (hp2 k) (A k) (hA k)).B (photonPerp _ (a n k g))
              (photonPerp _ (a n k g))) - RH.Thesis.weilForm (n : ℝ) g|) :
    RiemannHypothesis :=
  RH.Plans.DoorWiden.rh_of_brandt_banach (fun k => fltLevel I (p k) (hp k) (hp2 k) (A k) (hA k))
    (fun n k g => photonPerp _ (a n k g)) (fun _ _ _ _ _ _ => photonPerp_orth _ _) hbanach

/-- **Door: the Brandt–Banach widening on the FLT levels, clipped by the Hecke flow at `2`.** As `rh_of_flt_banach`,
with the vectors `X n k g` clipped by `N k` steps of size `dt k` of the flow of the Hecke Laplacian `3 − T₂` of each
level. On the proof path: `RH.RicciHorth.rh_of_brandt_banach_heckeClip` with its levels the FLT levels and its Hecke
prime `2`; the contraction `hbanach` is the open input, as there. -/
theorem rh_of_flt_banach_heckeClip (I : FLTLevelInputs) (p : ℕ → ℕ) (hp : ∀ k, (p k).Prime) (hp2 : ∀ k, p k ≠ 2)
    (A : ℕ → ValuationSubring (AlgebraicClosure ℚ)) (hA : ∀ k, (A k).LiesOverPrime (p k))
    [∀ k, DecidableEq (IsLocalRing.ResidueField (A k))]
    [∀ k, Fintype ↥(ssPlaces (p k) 1 (IsLocalRing.ResidueField (A k)))]
    [∀ k, DecidableEq ↥(ssPlaces (p k) 1 (IsLocalRing.ResidueField (A k)))]
    (dt : ℕ → ℝ) (N : ℕ → ℕ) (X : ℕ → ∀ k : ℕ, (ℝ → ℝ) → (fltLevel I (p k) (hp k) (hp2 k) (A k) (hA k)).V)
    (hbanach : ∀ n : ℕ, 2 ≤ n → ∀ g : ℝ → ℝ, RH.Thesis.IsWindow ((n : ℝ) + 1) g → RH.Thesis.poleMoment g = 0 →
      ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧ ∀ k,
        |(-(fltLevel I (p (k + 1)) (hp (k + 1)) (hp2 (k + 1)) (A (k + 1)) (hA (k + 1))).B
              (RH.RicciHorth.clip _ (RH.RicciHorth.heckeLap _ 2) (dt (k + 1)) (N (k + 1)) (X n (k + 1) g))
              (RH.RicciHorth.clip _ (RH.RicciHorth.heckeLap _ 2) (dt (k + 1)) (N (k + 1)) (X n (k + 1) g)))
            - RH.Thesis.weilForm (n : ℝ) g|
          ≤ κ * |(-(fltLevel I (p k) (hp k) (hp2 k) (A k) (hA k)).B
              (RH.RicciHorth.clip _ (RH.RicciHorth.heckeLap _ 2) (dt k) (N k) (X n k g))
              (RH.RicciHorth.clip _ (RH.RicciHorth.heckeLap _ 2) (dt k) (N k) (X n k g)))
            - RH.Thesis.weilForm (n : ℝ) g|) :
    RiemannHypothesis :=
  RH.RicciHorth.rh_of_brandt_banach_heckeClip (fun k => fltLevel I (p k) (hp k) (hp2 k) (A k) (hA k))
    (fun _ => 2) (fun _ => Set.mem_singleton 2) dt N X hbanach

end RH.FLTRamanujan.Levels
