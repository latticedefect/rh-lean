import Vendor.Whole.Dec15.CdData.HeBridge
import Vendor.Whole.Dec15.CdData.ClassFinite
import Vendor.Whole.Dec15.CdData.RamifiedExactly
import Vendor.Whole.Dec14.CdBalance.CdClassOne
import Definitions.Def_U64_WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder

/-!
# The Čerednik–Drinfeld shtuka at `2, 3, 5, 7, 13`

`cd_ss_shtuka_ramanujan_of_matching` with the quaternion side discharged at the five class-number-one primes:

* **Deuring's curve from the FLT statement** (`cd_ss_shtuka_ramanujan_of_deuring`): the supersingular curve `X₁` with
  `θ₁ : End(X₁) ≅ Λ₁` is taken from the FLT tree's
  `WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder`, so `X₁`, `θ₁` leave the
  hypotheses;
* **the five** (`cd_ss_shtuka_ramanujan_two`, `_three`, `_five`, `_seven`, `_thirteen`): `hdef` from
  `isDefiniteRamifiedExactlyAt_two` … `_thirteen`, the maximal order and `γ` from `gamma_two` … `gamma_thirteen`, its
  generators from `hurwitzOrder_eq_span`, `span_vLam1`, `span_vLam0`, `span_v13`. At `2` and `3` the class set has one
  element (`classNumberOne_two`, `classNumberOne_three`); at `5`, `7`, `13` it is finite by Minkowski
  (`finite_classSet`).

What each takes: the FLT tree's statements (the twenty of `cd_ss_shtuka_ramanujan_maximal`, the level-one matching,
Deuring's curve), a valuation ring `A` of `ℚ̄` over `q'` with its residue-field instances, finiteness of `ssPlaces`, and
modular-polynomial data with Kronecker's congruence, integral legs and positive widths.
-/

set_option autoImplicit false

noncomputable section

open QuaternionAlgebra RH.Thesis.Ricci.CMOrders IsDedekindDomain NumberField ModularCurve CerednikDrinfeld
open RH.CdBalance RHIntake.FLTInputs DesertOctavian.V172
open scoped Quaternion Pointwise TensorProduct

namespace RH.CdData

local instance fact_prime_five_cd : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance fact_prime_seven_cd : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance fact_prime_thirteen_cd : Fact (Nat.Prime 13) := ⟨by norm_num⟩

section Deuring

variable {a b : ℚ}

set_option synthInstance.maxHeartbeats 1600000 in
set_option maxHeartbeats 4000000 in
open Classical in
/-- **Deuring's curve from the FLT statement.** `cd_ss_shtuka_ramanujan_of_matching` with `X₁`, `θ₁` taken from the
FLT tree's Deuring statement: on `hdef`, a maximal order `Λ₁ = span ℤ v`, a global `γ` generating the prime above
`q'`, and the FLT tree's statements, the Čerednik–Drinfeld shtuka with the supersingular genus as moduli exists, and its
moduli is Ramanujan at every `ℓ ≠ q'`. -/
theorem cd_ss_shtuka_ramanujan_of_deuring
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
    (hKrC : ModularCurve_kroneckerCongruence)
    (hα : ModularCurve_heckeAlphaCIntegral_unconditional.{0})
    (hβ : ModularCurve_heckeBetaCIntegral_unconditional.{0})
    (hCorr : AlgebraicCurve_Divisor_correspondence_single.{0, 0, 0})
    (hWcomm : ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime.{0})
    (hWexch : ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime.{0})
    (hWpos : ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces.{0})
    (hPD : ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof.{0})
    (q' : ℕ) [Fact q'.Prime] (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime q')
    [IsAlgClosed (IsLocalRing.ResidueField A)] [DecidableEq (IsLocalRing.ResidueField A)]
    [CharP (IsLocalRing.ResidueField A) q'] [Algebra (ZMod q') (IsLocalRing.ResidueField A)]
    [Algebra.IsAlgebraic (ZMod q') (IsLocalRing.ResidueField A)]
    (a b : ℚ) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsMaximalOrder Λ₁)
    [Fintype ↥(ssPlaces q' 1 (IsLocalRing.ResidueField A))]
    [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ₁))]
    (hMatch : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hDeur : RHIntake.FLTInputs.WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder)
    (data : ModularPolynomialData q') (hKr : KroneckerCongruence q' data)
    (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ], (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral ∧
      (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hw : ∀ x : ↥(ssPlaces q' 1 (IsLocalRing.ResidueField A)), 0 < placeWidthChar q' 1 x.1)
    (v : Fin 4 → ℍ[ℚ, a, b]) (hRv : Submodule.span ℤ (Set.range v) = Λ₁)
    (γ : (ℍ[ℚ, a, b])ˣ) (hq : nrd (γ : ℍ[ℚ, a, b]) = q')
    (hγ : ∀ h : ℍ[ℚ, a, b], h ∈ γ • Λ₁ ↔ h ∈ Λ₁ ∧ (h = 0 ∨ 1 ≤ padicValRat q' (QuaternionAlgebra.nrd h))) :
    (∃ S : AbsShtukaInfPt (Fin 4) (AlgebraicCurve.Place (IsLocalRing.ResidueField A)
        (modularFunctionFieldC (IsLocalRing.ResidueField A) 1))
        (frobOnPlacesGeomLevel (IsLocalRing.ResidueField A) 1 data hKr),
      IsCdInf v (γ : ℍ[ℚ, a, b]) q' S.toInfModification ∧ S.leg = q' ∧
        S.moduli = RH.AbsoluteShtuka.ofGenus
          (RH.GluedGenus.ssGenus q' (IsLocalRing.ResidueField A) 1 data hKr hlegs hw)) ∧
    ∀ ℓ : Nat.Primes, (ℓ : ℕ) ≠ q' →
      ∃ F : YangMills.HalfStepFamily
          (RH.GluedGenus.ssGenus q' (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).ι,
        F.q = ℓ ∧ (∀ i j, F.count i j =
          (RH.GluedGenus.ssGenus q' (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).nbr ℓ i j) ∧ F.Ramanujan := by
  obtain ⟨X₁, _, hss, θ₁, hθ₁, hθ₁Λ⟩ := hDeur (κ := IsLocalRing.ResidueField A) q' a b hdef Λ₁ hΛ₁
  exact cd_ss_shtuka_ramanujan_of_matching hToric hComm hES hSMul hWeil hRedSmul hRedInj hRedIn hField hFrob hAlgCl
    hKrC hα hβ hCorr hWcomm hWexch hWpos hPD q' A hA X₁ hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ hMatch data hKr hlegs hw v hRv
    γ hq hγ

end Deuring

section Five

set_option synthInstance.maxHeartbeats 1600000 in
set_option maxHeartbeats 4000000 in
open Classical in
/-- **At `2`**: the Čerednik–Drinfeld shtuka of `hurwitzOrder` in `ℍ[ℚ, -1, -1]` with the supersingular genus as moduli exists, and its
moduli is Ramanujan at every `ℓ ≠ 2`, on the FLT tree's statements. The quaternion data (`hdef`,
the maximal order, its generators, the global `γ`) are discharged, the class set has one element. -/
theorem cd_ss_shtuka_ramanujan_two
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
    (hKrC : ModularCurve_kroneckerCongruence)
    (hα : ModularCurve_heckeAlphaCIntegral_unconditional.{0})
    (hβ : ModularCurve_heckeBetaCIntegral_unconditional.{0})
    (hCorr : AlgebraicCurve_Divisor_correspondence_single.{0, 0, 0})
    (hWcomm : ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime.{0})
    (hWexch : ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime.{0})
    (hWpos : ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces.{0})
    (hPD : ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof.{0})
    (hMatch : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hDeur : RHIntake.FLTInputs.WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime 2)
    [IsAlgClosed (IsLocalRing.ResidueField A)] [DecidableEq (IsLocalRing.ResidueField A)]
    [CharP (IsLocalRing.ResidueField A) 2] [Algebra (ZMod 2) (IsLocalRing.ResidueField A)]
    [Algebra.IsAlgebraic (ZMod 2) (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces 2 1 (IsLocalRing.ResidueField A))]
    (data : ModularPolynomialData 2) (hKr : KroneckerCongruence 2 data)
    (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ], (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral ∧
      (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hw : ∀ x : ↥(ssPlaces 2 1 (IsLocalRing.ResidueField A)), 0 < placeWidthChar 2 1 x.1) :
    ∃ γ : (ℍ[ℚ, -1, -1])ˣ, nrd (γ : ℍ[ℚ, -1, -1]) = 2 ∧
    (∃ S : AbsShtukaInfPt (Fin 4) (AlgebraicCurve.Place (IsLocalRing.ResidueField A)
          (modularFunctionFieldC (IsLocalRing.ResidueField A) 1))
          (frobOnPlacesGeomLevel (IsLocalRing.ResidueField A) 1 data hKr),
        IsCdInf (vHurwitz) (γ : ℍ[ℚ, -1, -1]) 2 S.toInfModification ∧ S.leg = 2 ∧
          S.moduli = RH.AbsoluteShtuka.ofGenus
            (RH.GluedGenus.ssGenus 2 (IsLocalRing.ResidueField A) 1 data hKr hlegs hw)) ∧
      ∀ ℓ : Nat.Primes, (ℓ : ℕ) ≠ 2 →
        ∃ F : YangMills.HalfStepFamily
            (RH.GluedGenus.ssGenus 2 (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).ι,
          F.q = ℓ ∧ (∀ i j, F.count i j =
            (RH.GluedGenus.ssGenus 2 (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).nbr ℓ i j) ∧ F.Ramanujan := by
  obtain ⟨hmax, γ, hγq, hγ⟩ := gamma_two
  have : Fintype (ClassSet (Submodule.finiteIdeleStabilizer (hurwitzOrder))) :=
    @Fintype.ofSubsingleton _ (ClassSet.mk _ 1) classNumberOne_two
  exact ⟨γ, hγq, cd_ss_shtuka_ramanujan_of_deuring hToric hComm hES hSMul hWeil hRedSmul hRedInj hRedIn hField
    hFrob hAlgCl hKrC hα hβ hCorr hWcomm hWexch hWpos hPD 2 A hA _ _ isDefiniteRamifiedExactlyAt_two (hurwitzOrder) hmax hMatch hDeur data hKr
    hlegs hw (vHurwitz) (hurwitzOrder_eq_span.symm) γ (by rw [hγq]; norm_num) hγ⟩

set_option synthInstance.maxHeartbeats 1600000 in
set_option maxHeartbeats 4000000 in
open Classical in
/-- **At `3`**: the Čerednik–Drinfeld shtuka of `Lam1 0` in `BB 0` with the supersingular genus as moduli exists, and its
moduli is Ramanujan at every `ℓ ≠ 3`, on the FLT tree's statements. The quaternion data (`hdef`,
the maximal order, its generators, the global `γ`) are discharged, the class set has one element. -/
theorem cd_ss_shtuka_ramanujan_three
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
    (hKrC : ModularCurve_kroneckerCongruence)
    (hα : ModularCurve_heckeAlphaCIntegral_unconditional.{0})
    (hβ : ModularCurve_heckeBetaCIntegral_unconditional.{0})
    (hCorr : AlgebraicCurve_Divisor_correspondence_single.{0, 0, 0})
    (hWcomm : ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime.{0})
    (hWexch : ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime.{0})
    (hWpos : ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces.{0})
    (hPD : ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof.{0})
    (hMatch : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hDeur : RHIntake.FLTInputs.WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime 3)
    [IsAlgClosed (IsLocalRing.ResidueField A)] [DecidableEq (IsLocalRing.ResidueField A)]
    [CharP (IsLocalRing.ResidueField A) 3] [Algebra (ZMod 3) (IsLocalRing.ResidueField A)]
    [Algebra.IsAlgebraic (ZMod 3) (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces 3 1 (IsLocalRing.ResidueField A))]
    (data : ModularPolynomialData 3) (hKr : KroneckerCongruence 3 data)
    (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ], (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral ∧
      (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hw : ∀ x : ↥(ssPlaces 3 1 (IsLocalRing.ResidueField A)), 0 < placeWidthChar 3 1 x.1) :
    ∃ γ : (BB 0)ˣ, nrd (γ : BB 0) = 3 ∧
    (∃ S : AbsShtukaInfPt (Fin 4) (AlgebraicCurve.Place (IsLocalRing.ResidueField A)
          (modularFunctionFieldC (IsLocalRing.ResidueField A) 1))
          (frobOnPlacesGeomLevel (IsLocalRing.ResidueField A) 1 data hKr),
        IsCdInf (vLam1 0) (γ : BB 0) 3 S.toInfModification ∧ S.leg = 3 ∧
          S.moduli = RH.AbsoluteShtuka.ofGenus
            (RH.GluedGenus.ssGenus 3 (IsLocalRing.ResidueField A) 1 data hKr hlegs hw)) ∧
      ∀ ℓ : Nat.Primes, (ℓ : ℕ) ≠ 3 →
        ∃ F : YangMills.HalfStepFamily
            (RH.GluedGenus.ssGenus 3 (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).ι,
          F.q = ℓ ∧ (∀ i j, F.count i j =
            (RH.GluedGenus.ssGenus 3 (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).nbr ℓ i j) ∧ F.Ramanujan := by
  obtain ⟨hmax, γ, hγq, hγ⟩ := gamma_three
  have : Fintype (ClassSet (Submodule.finiteIdeleStabilizer (Lam1 0))) :=
    @Fintype.ofSubsingleton _ (ClassSet.mk _ 1) classNumberOne_three
  exact ⟨γ, hγq, cd_ss_shtuka_ramanujan_of_deuring hToric hComm hES hSMul hWeil hRedSmul hRedInj hRedIn hField
    hFrob hAlgCl hKrC hα hβ hCorr hWcomm hWexch hWpos hPD 3 A hA _ _ (by convert isDefiniteRamifiedExactlyAt_three using 2; norm_num) (Lam1 0) hmax hMatch hDeur data hKr
    hlegs hw (vLam1 0) (span_vLam1 0) γ (by rw [hγq]; norm_num) hγ⟩

set_option synthInstance.maxHeartbeats 1600000 in
set_option maxHeartbeats 4000000 in
open Classical in
/-- **At `5`**: the Čerednik–Drinfeld shtuka of `Lam0 1` in `BA 1` with the supersingular genus as moduli exists, and its
moduli is Ramanujan at every `ℓ ≠ 5`, on the FLT tree's statements. The quaternion data (`hdef`,
the maximal order, its generators, the global `γ`) are discharged, and the class set is finite by Minkowski. -/
theorem cd_ss_shtuka_ramanujan_five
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
    (hKrC : ModularCurve_kroneckerCongruence)
    (hα : ModularCurve_heckeAlphaCIntegral_unconditional.{0})
    (hβ : ModularCurve_heckeBetaCIntegral_unconditional.{0})
    (hCorr : AlgebraicCurve_Divisor_correspondence_single.{0, 0, 0})
    (hWcomm : ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime.{0})
    (hWexch : ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime.{0})
    (hWpos : ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces.{0})
    (hPD : ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof.{0})
    (hMatch : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hDeur : RHIntake.FLTInputs.WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime 5)
    [IsAlgClosed (IsLocalRing.ResidueField A)] [DecidableEq (IsLocalRing.ResidueField A)]
    [CharP (IsLocalRing.ResidueField A) 5] [Algebra (ZMod 5) (IsLocalRing.ResidueField A)]
    [Algebra.IsAlgebraic (ZMod 5) (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces 5 1 (IsLocalRing.ResidueField A))]
    (data : ModularPolynomialData 5) (hKr : KroneckerCongruence 5 data)
    (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ], (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral ∧
      (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hw : ∀ x : ↥(ssPlaces 5 1 (IsLocalRing.ResidueField A)), 0 < placeWidthChar 5 1 x.1) :
    ∃ γ : (BA 1)ˣ, nrd (γ : BA 1) = 5 ∧
    (∃ S : AbsShtukaInfPt (Fin 4) (AlgebraicCurve.Place (IsLocalRing.ResidueField A)
          (modularFunctionFieldC (IsLocalRing.ResidueField A) 1))
          (frobOnPlacesGeomLevel (IsLocalRing.ResidueField A) 1 data hKr),
        IsCdInf (vLam0 1) (γ : BA 1) 5 S.toInfModification ∧ S.leg = 5 ∧
          S.moduli = RH.AbsoluteShtuka.ofGenus
            (RH.GluedGenus.ssGenus 5 (IsLocalRing.ResidueField A) 1 data hKr hlegs hw)) ∧
      ∀ ℓ : Nat.Primes, (ℓ : ℕ) ≠ 5 →
        ∃ F : YangMills.HalfStepFamily
            (RH.GluedGenus.ssGenus 5 (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).ι,
          F.q = ℓ ∧ (∀ i j, F.count i j =
            (RH.GluedGenus.ssGenus 5 (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).nbr ℓ i j) ∧ F.Ramanujan := by
  obtain ⟨hmax, γ, hγq, hγ⟩ := gamma_five
  have : Fintype (ClassSet (Submodule.finiteIdeleStabilizer (Lam0 1))) :=
    @Fintype.ofFinite _ (finite_classSet (by norm_num) (by norm_num) (Lam0 1) hmax.isOrder (vLam0 1) (span_vLam0 1))
  exact ⟨γ, hγq, cd_ss_shtuka_ramanujan_of_deuring hToric hComm hES hSMul hWeil hRedSmul hRedInj hRedIn hField
    hFrob hAlgCl hKrC hα hβ hCorr hWcomm hWexch hWpos hPD 5 A hA _ _ (by convert isDefiniteRamifiedExactlyAt_five using 2; norm_num) (Lam0 1) hmax hMatch hDeur data hKr
    hlegs hw (vLam0 1) (span_vLam0 1) γ (by rw [hγq]; norm_num) hγ⟩

set_option synthInstance.maxHeartbeats 1600000 in
set_option maxHeartbeats 4000000 in
open Classical in
/-- **At `7`**: the Čerednik–Drinfeld shtuka of `Lam1 1` in `BB 1` with the supersingular genus as moduli exists, and its
moduli is Ramanujan at every `ℓ ≠ 7`, on the FLT tree's statements. The quaternion data (`hdef`,
the maximal order, its generators, the global `γ`) are discharged, and the class set is finite by Minkowski. -/
theorem cd_ss_shtuka_ramanujan_seven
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
    (hKrC : ModularCurve_kroneckerCongruence)
    (hα : ModularCurve_heckeAlphaCIntegral_unconditional.{0})
    (hβ : ModularCurve_heckeBetaCIntegral_unconditional.{0})
    (hCorr : AlgebraicCurve_Divisor_correspondence_single.{0, 0, 0})
    (hWcomm : ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime.{0})
    (hWexch : ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime.{0})
    (hWpos : ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces.{0})
    (hPD : ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof.{0})
    (hMatch : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hDeur : RHIntake.FLTInputs.WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime 7)
    [IsAlgClosed (IsLocalRing.ResidueField A)] [DecidableEq (IsLocalRing.ResidueField A)]
    [CharP (IsLocalRing.ResidueField A) 7] [Algebra (ZMod 7) (IsLocalRing.ResidueField A)]
    [Algebra.IsAlgebraic (ZMod 7) (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces 7 1 (IsLocalRing.ResidueField A))]
    (data : ModularPolynomialData 7) (hKr : KroneckerCongruence 7 data)
    (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ], (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral ∧
      (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hw : ∀ x : ↥(ssPlaces 7 1 (IsLocalRing.ResidueField A)), 0 < placeWidthChar 7 1 x.1) :
    ∃ γ : (BB 1)ˣ, nrd (γ : BB 1) = 7 ∧
    (∃ S : AbsShtukaInfPt (Fin 4) (AlgebraicCurve.Place (IsLocalRing.ResidueField A)
          (modularFunctionFieldC (IsLocalRing.ResidueField A) 1))
          (frobOnPlacesGeomLevel (IsLocalRing.ResidueField A) 1 data hKr),
        IsCdInf (vLam1 1) (γ : BB 1) 7 S.toInfModification ∧ S.leg = 7 ∧
          S.moduli = RH.AbsoluteShtuka.ofGenus
            (RH.GluedGenus.ssGenus 7 (IsLocalRing.ResidueField A) 1 data hKr hlegs hw)) ∧
      ∀ ℓ : Nat.Primes, (ℓ : ℕ) ≠ 7 →
        ∃ F : YangMills.HalfStepFamily
            (RH.GluedGenus.ssGenus 7 (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).ι,
          F.q = ℓ ∧ (∀ i j, F.count i j =
            (RH.GluedGenus.ssGenus 7 (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).nbr ℓ i j) ∧ F.Ramanujan := by
  obtain ⟨hmax, γ, hγq, hγ⟩ := gamma_seven
  have : Fintype (ClassSet (Submodule.finiteIdeleStabilizer (Lam1 1))) :=
    @Fintype.ofFinite _ (finite_classSet (by norm_num) (by norm_num) (Lam1 1) hmax.isOrder (vLam1 1) (span_vLam1 1))
  exact ⟨γ, hγq, cd_ss_shtuka_ramanujan_of_deuring hToric hComm hES hSMul hWeil hRedSmul hRedInj hRedIn hField
    hFrob hAlgCl hKrC hα hβ hCorr hWcomm hWexch hWpos hPD 7 A hA _ _ (by convert isDefiniteRamifiedExactlyAt_seven using 2; norm_num) (Lam1 1) hmax hMatch hDeur data hKr
    hlegs hw (vLam1 1) (span_vLam1 1) γ (by rw [hγq]; norm_num) hγ⟩

set_option synthInstance.maxHeartbeats 1600000 in
set_option maxHeartbeats 4000000 in
open Classical in
/-- **At `13`**: the Čerednik–Drinfeld shtuka of `O13` in `B13` with the supersingular genus as moduli exists, and its
moduli is Ramanujan at every `ℓ ≠ 13`, on the FLT tree's statements. The quaternion data (`hdef`,
the maximal order, its generators, the global `γ`) are discharged, and the class set is finite by Minkowski. -/
theorem cd_ss_shtuka_ramanujan_thirteen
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
    (hKrC : ModularCurve_kroneckerCongruence)
    (hα : ModularCurve_heckeAlphaCIntegral_unconditional.{0})
    (hβ : ModularCurve_heckeBetaCIntegral_unconditional.{0})
    (hCorr : AlgebraicCurve_Divisor_correspondence_single.{0, 0, 0})
    (hWcomm : ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime.{0})
    (hWexch : ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime.{0})
    (hWpos : ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces.{0})
    (hPD : ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof.{0})
    (hMatch : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hDeur : RHIntake.FLTInputs.WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime 13)
    [IsAlgClosed (IsLocalRing.ResidueField A)] [DecidableEq (IsLocalRing.ResidueField A)]
    [CharP (IsLocalRing.ResidueField A) 13] [Algebra (ZMod 13) (IsLocalRing.ResidueField A)]
    [Algebra.IsAlgebraic (ZMod 13) (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces 13 1 (IsLocalRing.ResidueField A))]
    (data : ModularPolynomialData 13) (hKr : KroneckerCongruence 13 data)
    (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ], (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral ∧
      (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hw : ∀ x : ↥(ssPlaces 13 1 (IsLocalRing.ResidueField A)), 0 < placeWidthChar 13 1 x.1) :
    ∃ γ : (B13)ˣ, nrd (γ : B13) = 13 ∧
    (∃ S : AbsShtukaInfPt (Fin 4) (AlgebraicCurve.Place (IsLocalRing.ResidueField A)
          (modularFunctionFieldC (IsLocalRing.ResidueField A) 1))
          (frobOnPlacesGeomLevel (IsLocalRing.ResidueField A) 1 data hKr),
        IsCdInf (v13) (γ : B13) 13 S.toInfModification ∧ S.leg = 13 ∧
          S.moduli = RH.AbsoluteShtuka.ofGenus
            (RH.GluedGenus.ssGenus 13 (IsLocalRing.ResidueField A) 1 data hKr hlegs hw)) ∧
      ∀ ℓ : Nat.Primes, (ℓ : ℕ) ≠ 13 →
        ∃ F : YangMills.HalfStepFamily
            (RH.GluedGenus.ssGenus 13 (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).ι,
          F.q = ℓ ∧ (∀ i j, F.count i j =
            (RH.GluedGenus.ssGenus 13 (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).nbr ℓ i j) ∧ F.Ramanujan := by
  obtain ⟨hmax, γ, hγq, hγ⟩ := gamma_thirteen
  have : Fintype (ClassSet (Submodule.finiteIdeleStabilizer (O13))) :=
    @Fintype.ofFinite _ (finite_classSet (by norm_num) (by norm_num) (O13) hmax.isOrder (v13) (span_v13))
  exact ⟨γ, hγq, cd_ss_shtuka_ramanujan_of_deuring hToric hComm hES hSMul hWeil hRedSmul hRedInj hRedIn hField
    hFrob hAlgCl hKrC hα hβ hCorr hWcomm hWexch hWpos hPD 13 A hA _ _ isDefiniteRamifiedExactlyAt_thirteen (O13) hmax hMatch hDeur data hKr
    hlegs hw (v13) (span_v13) γ (by rw [hγq]; norm_num) hγ⟩

end Five

end RH.CdData
