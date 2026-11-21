import ThetaLifts
import FLTRamanujanLevels

/-!
# ThetaEveryLevel: the theta lift's coefficient bound at every level

The door that applies `RH.ThetaLifts.ramanujan_iff_theta` to the record's every-level bound. For every odd prime level `p`
and every Hecke prime `ℓ ≠ p`, the supersingular places mod `p` carry a `YangMills.HalfStepFamily` at `ℓ` (counts FLT's
supersingular Hecke matrix transposed, masses `1/w`). Its theta lift satisfies `θ_ℓ(Bu, u) ≤ 4ℓ θ₁(u, u)` on mass-zero `u`.
The twenty FLT statements of `RH.FLTRamanujan.Levels.ramanujan_every_level` are the hypotheses. On the proof path: the levels'
side of the theta lift at every level, the input the pencil doors (`fltPencil_nonneg`, `rh_of_flt_deficit_limit`) take.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

noncomputable section

namespace RH.ThetaLifts

open ModularCurve CerednikDrinfeld Polynomial RHIntake.FLTInputs
open scoped Matrix

/-- **The theta lift's coefficient bound at every level**, from the FLT statements. -/
theorem theta_bound_every_level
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
    (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    ∃ F : YangMills.HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc j i) ∧
      (∀ i, F.mass i = 1 / (placeWidthChar p 1 i.1 : ℝ)) ∧
      ∀ u, (∑ i, F.mass i * u i = 0) → thetaCoeff F (hecke F u) u ≤ 4 * (F.q : ℝ) * normCoeff F u u := by
  obtain ⟨F, hq, hc, hm, hR⟩ := RH.FLTRamanujan.Levels.ramanujan_every_level hToric hComm hES hSMul hWeil hRedSmul hRedInj
    hRedIn hField hFrob hAlgCl hKr hα hβ hCorr hWcomm hWexch hWpos hPD p hp A hA ℓ hℓp hαc hβc
  exact ⟨F, hq, hc, hm, (ramanujan_iff_theta F).1 hR⟩

end RH.ThetaLifts

end

#print axioms RH.ThetaLifts.theta_bound_every_level
