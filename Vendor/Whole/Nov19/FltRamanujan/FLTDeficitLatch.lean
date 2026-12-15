-- MOVED from intake/raw/plans_2026-11-19/flt_ramanujan/FLTDeficitLatch.lean@b75b7a677 (whole file, raw).
import Vendor.Nov19.FLTRamanujanLevels import Theorems.Thm_RH_FLTRamanujan_Levels_aeval_ofReal_eq_zero import Theorems.Thm_RH_FLTRamanujan_Levels_ssHeckeMatrixC_apply import Theorems.Thm_RH_FLTRamanujan_Levels_ramanujan_of_normPoly import Theorems.Thm_RH_FLTRamanujan_Levels_lam_sq_le_of_ramanujan import Theorems.Thm_RH_FLTRamanujan_Levels_coe_aeval_lattice import Theorems.Thm_RH_FLTRamanujan_Levels_ramanujan_every_level import Theorems.Thm_RH_FLTRamanujan_Levels_ssHeckeMatrixC_balance import Theorems.Thm_RH_FLTRamanujan_Levels_rh_of_flt_sites import Theorems.Thm_RH_FLTRamanujan_Levels_ssHeckeMatrixC_nonneg import Theorems.Thm_RH_FLTRamanujan_Levels_rh_of_flt_sites_vitali import Theorems.Thm_RH_FLTRamanujan_Levels_flt_site_sq_le_four import Definitions.Def_U64_AlgebraicCurve_Divisor_correspondence_single import Definitions.Def_U64_ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof import Definitions.Def_U64_ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces import Definitions.Def_U64_Def_ModularCurve_PlaceWidthChar import Theorems.Thm_ModularCurve_jWidthChar_of_ne import Theorems.Thm_ModularCurve_jWidthChar_map import Theorems.Thm_ModularCurve_placeWidthChar_eq_div import Theorems.Thm_ModularCurve_jWidthChar_three_of_ne_zero import Theorems.Thm_ModularCurve_placeWidthChar_of_five_le import Theorems.Thm_ModularCurve_jWidthChar_two_of_ne_zero import Theorems.Thm_ModularCurve_jWidthChar_pos import Theorems.Thm_ModularCurve_jWidthChar_three_of_eq_zero import Theorems.Thm_ModularCurve_jWidthChar_of_five_le import Theorems.Thm_ModularCurve_jWidthChar_two_of_eq_zero import Theorems.Thm_ModularCurve_placeWidthChar_of_placeRamificationJ_eq_zero import Theorems.Thm_ModularCurve_jWidthChar_dvd_twelve import Theorems.Thm_ModularCurve_placeWidthChar_of_ne import Theorems.Thm_ModularCurve_jWidthChar_zero_char import Theorems.Thm_ModularCurve_jWidthChar_eq_or import Definitions.Def_U64_ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime import Definitions.Def_U64_ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime import Theorems.Thm_RHIntake_BrandtRamanujan_brandt_ramanujan_of_flt import Theorems.Thm_RHIntake_BrandtRamanujan_eigen_reindex import Theorems.Thm_RHIntake_BrandtRamanujan_weil_jZero_of_flt import Definitions.Def_U64_ModularCurve_heckeBetaCIntegral_unconditional import Definitions.Def_U64_ModularCurve_heckeAlphaCIntegral_unconditional import Definitions.Def_U64_ModularCurve_kroneckerCongruence import Definitions.Def_U64_ModularCurve_ssPlaces_finite import Definitions.Def_U64_ValuationSubring_algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat import Definitions.Def_U64_ValuationSubring_isAlgClosed_residueField_of_isAlgClosed import Definitions.Def_U64_ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure import Definitions.Def_U64_ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull import Definitions.Def_U64_ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd import Definitions.Def_U64_ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero import Definitions.Def_U64_ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt import Definitions.Def_U64_ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt import Definitions.Def_U64_ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar import Definitions.Def_U64_ModularCurve_frobeniusQuadratic_JZero import Definitions.Def_U64_ModularCurve_heckeOperatorsCommuteBar import Definitions.Def_U64_ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC import Definitions.Def_U64_CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring import Definitions.Def_U64_WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder import Definitions.Def_U64_RamanujanOfToric import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_eq_zero_of_eigen import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_normPoly import Theorems.Thm_RHIntake_BrandtRamanujan_norm_le_of_aeval_normPoly_eq_zero import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_mul_sub_eq_zero import Theorems.Thm_RHIntake_BrandtRamanujan_norm_eq_sqrt_of_mul import Theorems.Thm_RHIntake_BrandtRamanujan_eq_conj_iff_norm_eq_sqrt import Theorems.Thm_RHIntake_BrandtRamanujan_eval₂_normPoly import Theorems.Thm_RHIntake_BrandtRamanujan_pow_eq_ac import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_apply_eq_sum import Theorems.Thm_RHIntake_BrandtRamanujan_ramanujan_of_toric import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_intertwine import Theorems.Thm_RHIntake_BrandtRamanujan_dvd_of_forall_hom import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_normPoly_of_commute import Theorems.Thm_RHIntake_BrandtRamanujan_eq_zero_of_forall_pow_dvd import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_normPoly_eq_zero_of_torsion import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_eq_of_eqOn_torsion import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_eq_normA_normC import Theorems.Thm_RHIntake_BrandtRamanujan_aeval_eq_zero_on_lattice import Theorems.Thm_RHIntake_BrandtRamanujan_inv_eq_conj_iff_norm_eq_one import Definitions.Def_U64_RamanujanFromWeil import Theorems.Thm_RH_FLTRamanujan_commute_of_es import Theorems.Thm_RH_FLTRamanujan_ramanujan_of_eichlerShimura_weil import Theorems.Thm_RH_FLTRamanujan_realPoly_root import Theorems.Thm_RH_FLTRamanujan_aeval_map_int import Theorems.Thm_RH_FLTRamanujan_real_kill_of_int_kill import Theorems.Thm_RH_FLTRamanujan_repr_pow_apply import Theorems.Thm_RH_FLTRamanujan_ramanujan_of_weil import Theorems.Thm_RH_FLTRamanujan_commute_aeval import Theorems.Thm_RH_FLTRamanujan_familyOf_ramanujan import Theorems.Thm_RH_FLTRamanujan_aeval_toEuclideanLin_apply import Theorems.Thm_RH_FLTRamanujan_realPoly_aeval_eq_zero import Theorems.Thm_RH_FLTRamanujan_familyOf_kill import Theorems.Thm_RH_FLTRamanujan_ramanujan_of_aeval import Theorems.Thm_RH_FLTRamanujan_conj_pow_eq import Theorems.Thm_RH_FLTRamanujan_exists_hom_ne_zero import Theorems.Thm_RH_FLTRamanujan_norm_sq_le_of_aeval_eq_zero import Theorems.Thm_RH_FLTRamanujan_conj_aeval_eq import Theorems.Thm_RH_FLTRamanujan_pow_toEuclideanLin_apply import Theorems.Thm_RH_FLTRamanujan_repr_aeval_apply import Definitions.Def_U64_LatticeClasses import Theorems.Thm_YangMills_Walk_sqLoss_step_le import Theorems.Thm_YangMills_sum_sq_diag import Theorems.Thm_YangMills_level167_three_sqLoss import Theorems.Thm_YangMills_level167_two_sqLoss import Theorems.Thm_YangMills_cert167N3_pos import Theorems.Thm_YangMills_HalfStepFamily_ramanujan_of_certificate import Theorems.Thm_YangMills_Walk_loss_add_const import Theorems.Thm_YangMills_Walk_wsum_add_const import Theorems.Thm_YangMills_HalfStepFamily_r_sq import Theorems.Thm_YangMills_Walk_dissipation_ge import Theorems.Thm_YangMills_level11_three_sqLoss import Theorems.Thm_YangMills_HalfStepFamily_kappa_le_one import Theorems.Thm_YangMills_Walk_ip_sq_le import Theorems.Thm_YangMills_Walk_gap_form_of_sq import Theorems.Thm_YangMills_level167_two_dissipation import Theorems.Thm_YangMills_level11_three_ramanujan import Theorems.Thm_YangMills_HalfStepFamily_kappa_nonneg import Theorems.Thm_YangMills_cert167a3_nonneg import Theorems.Thm_YangMills_sum_sq_linear import Theorems.Thm_YangMills_Walk_sqLoss_iterate_le import Theorems.Thm_YangMills_level167_three_ramanujan import Theorems.Thm_YangMills_HalfStepFamily_contracts import Theorems.Thm_YangMills_cert167a_nonneg import Theorems.Thm_YangMills_Walk_ip_self_nonneg import Theorems.Thm_YangMills_cert167N_pos import Theorems.Thm_YangMills_level167_two_ramanujan import Theorems.Thm_YangMills_Walk_ip_step_left import Theorems.Thm_YangMills_HalfStepFamily_sqLoss_step_le import Theorems.Thm_YangMills_HalfStepFamily_poincare import Theorems.Thm_YangMills_HalfStepFamily_sqLoss_iterate_le import Theorems.Thm_YangMills_HalfStepFamily_dissipation_ge import Theorems.Thm_YangMills_cert167_three_entry import Theorems.Thm_YangMills_HalfStepFamily_one_sub_r import Theorems.Thm_YangMills_sq_linear import Theorems.Thm_YangMills_level11_two_ramanujan import Theorems.Thm_YangMills_level167_three_dissipation import Theorems.Thm_YangMills_oneClass_ramanujan import Theorems.Thm_YangMills_level11_two_sqLoss import Theorems.Thm_YangMills_HalfStepFamily_r_nonneg import Theorems.Thm_YangMills_qf_comb import Theorems.Thm_YangMills_Walk_poincare import Theorems.Thm_YangMills_Walk_ip_add_const import Theorems.Thm_YangMills_cert167_entry import Theorems.Thm_YangMills_Walk_wsum_step import Theorems.Thm_YangMills_Walk_sqLoss_add_const import Theorems.Thm_YangMills_Walk_total_pos import Theorems.Thm_YangMills_Walk_step_add_const import Definitions.Def_U64_WalkEntropy import Theorems.Thm_YangMills_Walk_hasDerivAt_R import Theorems.Thm_YangMills_Walk_dissipation_nonneg import Theorems.Thm_YangMills_Walk_sum_c_col import Theorems.Thm_YangMills_Walk_sum_c_row import Theorems.Thm_YangMills_Walk_c_nonneg import Theorems.Thm_YangMills_Walk_log_sub_log_sq_le import Theorems.Thm_YangMills_Walk_loss_nonneg import Theorems.Thm_YangMills_Walk_loss_log_le_dissipation import Theorems.Thm_YangMills_Walk_sum_rate_eq_dissipation import Theorems.Thm_YangMills_Walk_c_symm import Theorems.Thm_YangMills_Walk_R_step_le import Theorems.Thm_YangMills_Walk_loss_eq
import Vendor.Whole.Nov19.BrandtLatch

/-!
# The FLT pencil on the one-prime deficit door (2026-11-19)

`RH.BrandtLatch.riemannHypothesis_of_deficit_limit` (sealed): forms that are nonnegative on pole-free windows and converge
to `ζ`'s deficit at one prime `q`, `4q · W(v) − W(T_q v)`, give `RamanujanAt q`, hence RH. Its finite counterpart here is the
FLT pencil at an odd prime level `p ≠ q`: `4q · Σ u²/w − Σ (B(q)ᵀ u)²/w` on the supersingular places mod `p`, `w` the place
widths, nonnegative on the vectors with `Σ u/w = 0` by `ramanujan_every_level` (FLT's Ramanujan bound at `q`). No Brandt
tower is used. Built by `sh test_inputs.sh FLTDeficitLatch`.

* `fltPencil`: the pencil.
* `fltPencil_nonneg`: it is nonnegative on mass-zero vectors, given the twenty FLT statements of `ramanujan_every_level`.
* `rh_of_flt_deficit_limit`: the deficit door on the FLT levels; open input `hconv`, the convergence of the pencils to
  `ζ`'s deficit at `q`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

open ModularCurve Filter Topology

namespace RH.FLTRamanujan.Levels

open RHIntake.FLTInputs in
/-- The FLT pencil at the prime `q` on the supersingular places mod `p` (over the residue field of `A`):
`4q · Σ u(a)²/w(a) − Σ (Σ_b B(q)(b, a) u(b))²/w(a)`, `w = placeWidthChar p 1` and `B(q)` FLT's supersingular Hecke
matrix. On the proof path: the forms of the one-prime deficit door, the finite counterpart of `ζ`'s deficit at `q`. -/
noncomputable def fltPencil (hα : ModularCurve_heckeAlphaCIntegral_unconditional.{0})
    (hβ : ModularCurve_heckeBetaCIntegral_unconditional.{0}) (p q : ℕ) [NeZero q]
    (A : ValuationSubring (AlgebraicClosure ℚ)) [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (u : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ) : ℝ :=
  4 * q * ∑ a, u a ^ 2 / (placeWidthChar p 1 a.1 : ℝ) -
    ∑ a, (∑ b, (ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 q (hα _ 1 q) (hβ _ 1 q) b a : ℝ) * u b) ^ 2 /
      (placeWidthChar p 1 a.1 : ℝ)

open RHIntake.FLTInputs in
/-- The FLT pencil at a prime `q ≠ p` is nonnegative on the vectors with `Σ u/w = 0`, given the twenty FLT statements of
`ramanujan_every_level`. On the proof path: the nonnegativity hypothesis of the one-prime deficit door, at every odd
prime level. -/
theorem fltPencil_nonneg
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
    (p : ℕ) (hp : p.Prime) (q : ℕ) (hq : q.Prime) (hqp : q ≠ p) [NeZero q]
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (u : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ)
    (hu : ∑ a, u a / (placeWidthChar p 1 a.1 : ℝ) = 0) :
    0 ≤ fltPencil hα hβ p q A u := by
  have : NeZero ((⟨q, hq⟩ : Nat.Primes) : ℕ) := ⟨hq.ne_zero⟩
  obtain ⟨F, hFq, hcount, hmass, hram⟩ := ramanujan_every_level hToric hComm hES hSMul hWeil hRedSmul hRedInj hRedIn
    hField hFrob hAlgCl hKr hα hβ hCorr hWcomm hWexch hWpos hPD p hp A hA ⟨q, hq⟩ hqp (hα _ 1 q) (hβ _ 1 q)
  have hu' : ∑ a, F.mass a * u a = 0 := by
    rw [← hu]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hmass]; ring
  have h := hram u hu'
  rw [hFq] at h
  have e1 : ∑ a, F.mass a * u a ^ 2 = ∑ a, u a ^ 2 / (placeWidthChar p 1 a.1 : ℝ) :=
    Finset.sum_congr rfl fun a _ => by rw [hmass]; ring
  have e2 : ∑ a, F.mass a * (∑ b, (F.count a b : ℝ) * u b) ^ 2 =
      ∑ a, (∑ b, (ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 q (hα _ 1 q) (hβ _ 1 q) b a : ℝ) * u b) ^ 2 /
        (placeWidthChar p 1 a.1 : ℝ) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hc : ∀ b, (F.count a b : ℝ) =
        (ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 q (hα _ 1 q) (hβ _ 1 q) b a : ℝ) := fun b => by
      have := hcount a b
      exact_mod_cast this
    simp only [hc]
    rw [hmass]; ring
  rw [e1, e2] at h
  unfold fltPencil
  push_cast at h
  linarith

open RHIntake.FLTInputs in
/-- **Door: the FLT pencils on the one-prime deficit door.** Fix a prime `q`. For odd primes `p k ≠ q`, valuation rings
`A k` over them and maps `Φ k y` from windows to the supersingular places mod `p k` that send pole-free windows to
vectors with `Σ u/w = 0`: if the FLT pencils at `q` on those vectors converge to `ζ`'s deficit at `q`,
`4q · W(v) − W(T_q v)`, on every pole-free window `v` with `T_q v` a window, then `RiemannHypothesis`, given the twenty FLT
statements of `ramanujan_every_level`. On the proof path: `RH.BrandtLatch.riemannHypothesis_of_deficit_limit` (the
deficit inequality is closed under limits, then `RH.BoundGivesHeat.riemannHypothesis_of_ramanujanAt`) with its forms the
FLT pencils, nonnegative at every level by FLT's Ramanujan bound; the open input is the convergence `hconv`, as there. -/
theorem rh_of_flt_deficit_limit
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
    {q : ℕ} (hq : q.Prime) [NeZero q]
    (p : ℕ → ℕ) (hp : ∀ k, (p k).Prime) (hpq : ∀ k, q ≠ p k)
    (A : ℕ → ValuationSubring (AlgebraicClosure ℚ)) (hA : ∀ k, (A k).LiesOverPrime (p k))
    [∀ k, DecidableEq (IsLocalRing.ResidueField (A k))]
    [∀ k, Fintype ↥(ssPlaces (p k) 1 (IsLocalRing.ResidueField (A k)))]
    [∀ k, DecidableEq ↥(ssPlaces (p k) 1 (IsLocalRing.ResidueField (A k)))]
    (Φ : ∀ k, ℝ → (ℝ → ℝ) → ↥(ssPlaces (p k) 1 (IsLocalRing.ResidueField (A k))) → ℝ)
    (hcusp : ∀ k y v, 1 < y → RH.Thesis.IsWindow y v → RH.Thesis.poleMoment v = 0 →
      ∑ a, Φ k y v a / (placeWidthChar (p k) 1 a.1 : ℝ) = 0)
    (hconv : ∀ y v, 1 < y → RH.Thesis.IsWindow y v → RH.Thesis.IsWindow y (RH.NaturalHodge.heckeW q v) →
      RH.Thesis.poleMoment v = 0 →
      Tendsto (fun k => fltPencil hα hβ (p k) q (A k) (Φ k y v)) atTop (𝓝 (RH.BrandtLatch.zetaDeficit q y v))) :
    RiemannHypothesis :=
  RH.BrandtLatch.riemannHypothesis_of_deficit_limit hq (fun k y v => fltPencil hα hβ (p k) q (A k) (Φ k y v))
    (fun k y v hy hv _ hm => fltPencil_nonneg hToric hComm hES hSMul hWeil hRedSmul hRedInj hRedIn hField hFrob hAlgCl
      hKr hα hβ hCorr hWcomm hWexch hWpos hPD (p k) (hp k) q hq (hpq k) (A k) (hA k) (Φ k y v)
      (hcusp k y v hy hv hm))
    hconv

end RH.FLTRamanujan.Levels
