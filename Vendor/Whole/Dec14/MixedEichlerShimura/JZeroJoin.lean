import Vendor.Whole.Dec14.MixedEichlerShimura.PicCongruence
import Vendor.FLT.Definitions.Def_ModularCurve_HeckeModule
import Definitions.Def_U64_ModularCurve_frobeniusQuadratic_JZero
import Theorems.Thm_RH_GluedGenus_ramanujan_ssGenus

/-!
# Eichler–Shimura on `J₀(N)` from the congruence on places, and the shtuka's Ramanujan bound

Eichler–Shimura on `J₀(N)` needs a reduction that carries `T_ℓ` to `Fr + Ver`, Frobenius to `Fr`, and is injective on
torsion; `Ver ∘ Fr = ℓ` then closes `σ² − T_ℓ σ + ℓ = 0`. Here the reduction is the FLT tree's `laurentReduction` to the
curve `modularFunctionFieldC` mod `ℓ`; its `T_ℓ` clause is `heckeCongruence_pic0` (from `PlaceCongruence`) and
`Ver ∘ Fr = ℓ` is the FLT tree's. This joins the congruence on places to the shtuka's Ramanujan bound.
-/

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 400000

noncomputable section

namespace RH.MixedEichlerShimura

open ModularCurve AlgebraicCurve IsLocalRing

attribute [local instance] heckeModuleBar

/-- The residue field of a place `A` of `ℚ̄` over a prime `ℓ` has characteristic `ℓ`. On the proof path it supplies the
characteristic the special fibre needs. -/
theorem charP_residueField_of_liesOverPrime {A : ValuationSubring (AlgebraicClosure ℚ)} {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hA : A.LiesOverPrime ℓ) : CharP (ResidueField A) ℓ := by
  have hmem : (ℓ : AlgebraicClosure ℚ) ∈ A.nonunits := hA
  have hv : A.valuation (ℓ : AlgebraicClosure ℚ) < 1 := (A.mem_nonunits_iff).1 hmem
  have hmax : (ℓ : A) ∈ maximalIdeal A := by
    rw [A.valuation_lt_one_iff]
    simpa using hv
  have h0 : ((ℓ : ℕ) : ResidueField A) = 0 := by
    rw [← map_natCast (residue A), residue_eq_zero_iff]
    exact hmax
  exact (CharP.charP_iff_prime_eq_zero hℓ).2 h0

/-- **The special-fibre data at a prime `ℓ` and a place `A` over it.** The residue field is algebraically closed and
`modularFunctionFieldC` over it is a curve; Kronecker's data; the FLT tree's inputs for `T_ℓ` on `J₀(N)`; a reduction of
`X₀(N)` to the curve mod `ℓ`; the congruence on places (`PlaceCongruence`); the reduction takes a Frobenius at `A` to the
Frobenius pushforward and is injective on `p`-power torsion. On the proof path it is the one bundle Eichler–Shimura on
`J₀(N)` rests on, with `T_ℓ ≡ Fr + Ver` on `Pic⁰` and `Ver ∘ Fr = ℓ` supplied as theorems. -/
structure SpecialFibreData (N p ℓ : ℕ) [NeZero N] [NeZero ℓ] [Fact ℓ.Prime]
    (A : ValuationSubring (AlgebraicClosure ℚ)) [CharP (ResidueField A) ℓ] where
  [algClosed : IsAlgClosed (ResidueField A)]
  [curve : IsCurveOver (ResidueField A) (modularFunctionFieldC (ResidueField A) N)]
  data : ModularPolynomialData ℓ
  hKr : KroneckerCongruence ℓ data
  hα : HeckeAlphaBarIntegral (AlgebraicClosure ℚ) N ℓ
  hβ : HeckeBetaBarIntegral (AlgebraicClosure ℚ) N ℓ
  [principal : HasPrincipalDivisors (AlgebraicClosure ℚ)
    (laurentBaseChange (AlgebraicClosure ℚ) (modularFunctionFieldFull (N * ℓ)))]
  hFI : FundamentalIdentityAlong (AlgebraicClosure ℚ) (heckeBetaBar (AlgebraicClosure ℚ) N ℓ) hβ
  hfin : FiniteAlong (AlgebraicClosure ℚ) (heckeAlphaBar (AlgebraicClosure ℚ) N ℓ)
  hN : NormFormulaAlong (AlgebraicClosure ℚ) (heckeAlphaBar (AlgebraicClosure ℚ) N ℓ) hfin
  hIn : LaurentReductionInputs A (residue A) (modularFunctionFieldFull N)
    (modularFunctionFieldC (ResidueField A) N)
  places : PlaceCongruence N ℓ A data hKr hα hβ
  frobenius_comm : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, A.IsFrobeniusAt σ ℓ → ∀ x : JZero N,
    laurentReduction A (residue A) (modularFunctionFieldFull N) (modularFunctionFieldC (ResidueField A) N) (σ • x) =
      frobeniusPushforwardGeomLevelPic0OfIsCurveOver (ResidueField A) N data hKr
        (laurentReduction A (residue A) (modularFunctionFieldFull N) (modularFunctionFieldC (ResidueField A) N) x)
  injective_torsion : ∀ x : JZero N, (∃ n : ℕ, p ^ n • x = 0) →
    laurentReduction A (residue A) (modularFunctionFieldFull N) (modularFunctionFieldC (ResidueField A) N) x = 0 →
      x = 0

/-- **Eichler–Shimura on `J₀(N)` from the special-fibre data.** If every level `N`, `p`, prime `ℓ ∤ Np` and place `A`
over `ℓ` has `SpecialFibreData`, the FLT statement `ModularCurve_frobeniusQuadratic_JZero` holds. The image of
`σ²x − T_ℓσx + ℓx` is `F²y − (F + V)Fy + ℓy = ℓy − VFy = 0`, with `T_ℓ ↦ F + V` from `heckeCongruence_pic0` and
`VF = ℓ` from the FLT tree. On the proof path it joins the congruence on places to `hES`. -/
theorem frobeniusQuadratic_JZero_of_specialFibreData
    (h : ∀ (N p : ℕ) [NeZero N], HeckeOperatorsCommuteBar N → ∀ (ℓ : ℕ) [NeZero ℓ] [Fact ℓ.Prime], ¬ ℓ ∣ N * p →
      ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime ℓ → ∀ [CharP (ResidueField A) ℓ],
        Nonempty (SpecialFibreData N p ℓ A)) :
    RHIntake.FLTInputs.ModularCurve_frobeniusQuadratic_JZero := by
  intro N p _ hcomm _ ℓ hℓ hdvd A hA σ hσ x hx
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have := charP_residueField_of_liesOverPrime hℓ hA
  obtain ⟨R⟩ := h N p hcomm ℓ hdvd A hA
  have := R.algClosed
  have := R.curve
  have := R.principal
  have hT : ∀ y : JZero N,
      laurentReduction A (residue A) (modularFunctionFieldFull N) (modularFunctionFieldC (ResidueField A) N)
          (heckeGen (⟨ℓ, hℓ⟩ : Nat.Primes) • y) =
        frobeniusPushforwardGeomLevelPic0OfIsCurveOver (ResidueField A) N R.data R.hKr
            (laurentReduction A (residue A) (modularFunctionFieldFull N) (modularFunctionFieldC (ResidueField A) N) y) +
          frobeniusPullbackGeomLevelPic0OfIsCurveOver (ResidueField A) N R.data R.hKr
            (laurentReduction A (residue A) (modularFunctionFieldFull N)
              (modularFunctionFieldC (ResidueField A) N) y) := by
    intro y
    have e1 := heckeModuleBar_heckeGen_smul hcomm (⟨ℓ, hℓ⟩ : Nat.Primes) y
    have e2 := heckeCongruence_pic0 N ℓ A R.data R.hKr R.hα R.hβ R.hFI R.hfin R.hN R.hIn R.places y
    have e3 := heckeFibreGeomLevelPic0OfIsCurveOver_eq_add (ResidueField A) N R.data R.hKr
      (laurentReduction A (residue A) (modularFunctionFieldFull N) (modularFunctionFieldC (ResidueField A) N) y)
    exact (congrArg _ e1).trans (e2.trans e3)
  have hVF : ∀ z : Pic0 (ResidueField A) (modularFunctionFieldC (ResidueField A) N),
      frobeniusPullbackGeomLevelPic0OfIsCurveOver (ResidueField A) N R.data R.hKr
        (frobeniusPushforwardGeomLevelPic0OfIsCurveOver (ResidueField A) N R.data R.hKr z) = ℓ • z := by
    intro z
    rw [frobeniusPullbackPushforwardGeomLevelPic0OfIsCurveOver, natCast_zsmul]
  refine R.injective_torsion _ ?_ ?_
  · obtain ⟨n, hn⟩ := hx
    refine ⟨n, ?_⟩
    let f : JZero N →+ JZero N :=
      (DistribSMul.toAddMonoidHom (JZero N) σ).comp (DistribSMul.toAddMonoidHom (JZero N) σ)
        - (DistribSMul.toAddMonoidHom (JZero N) (heckeGen ⟨ℓ, hℓ⟩)).comp (DistribSMul.toAddMonoidHom (JZero N) σ)
        + ℓ • AddMonoidHom.id (JZero N)
    have hf : f x = σ • σ • x - heckeGen ⟨ℓ, hℓ⟩ • (σ • x) + ℓ • x := rfl
    rw [← hf, ← map_nsmul, hn, map_zero]
  · simp only [map_add, map_sub, map_nsmul, hT, R.frobenius_comm σ hσ, hVF]
    abel

open CerednikDrinfeld RHIntake.FLTInputs in
/-- **The shtuka's Ramanujan bound from the congruence on places.** The conclusion of `RH.GluedGenus.ramanujan_ssGenus`
with the FLT statement `ModularCurve_frobeniusQuadratic_JZero` replaced by the special-fibre data at every prime, whose
`T_ℓ` clause is the congruence on places. On the proof path it is the join of `PlaceCongruence` to the shtuka. -/
theorem ramanujan_ssGenus_of_specialFibreData
    (hToric : ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC)
    (hComm : ModularCurve_heckeOperatorsCommuteBar)
    (hSF : ∀ (N p : ℕ) [NeZero N], HeckeOperatorsCommuteBar N → ∀ (ℓ : ℕ) [NeZero ℓ] [Fact ℓ.Prime], ¬ ℓ ∣ N * p →
      ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime ℓ → ∀ [CharP (ResidueField A) ℓ],
        Nonempty (SpecialFibreData N p ℓ A))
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
    (p : ℕ) [Fact p.Prime] (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [CharP (IsLocalRing.ResidueField A) p]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (data : ModularPolynomialData p) (hKr : KroneckerCongruence p data)
    (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ], (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral ∧
      (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hw : ∀ x : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)), 0 < placeWidthChar p 1 x.1)
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)] :
    ∃ F : YangMills.HalfStepFamily (RH.GluedGenus.ssGenus p (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).ι,
      F.q = ℓ ∧
      (∀ i j, F.count i j = (RH.GluedGenus.ssGenus p (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).nbr ℓ i j) ∧
      (∀ i, F.mass i = 1 / ((RH.GluedGenus.ssGenus p (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).aut i : ℝ)) ∧
      F.Ramanujan :=
  RH.GluedGenus.ramanujan_ssGenus hToric hComm (frobeniusQuadratic_JZero_of_specialFibreData hSF) hSMul hWeil
    hRedSmul hRedInj hRedIn hField hFrob hAlgCl hKrC hα hβ hCorr hWcomm hWexch hWpos hPD p A hA data hKr hlegs hw ℓ
    hℓp

end RH.MixedEichlerShimura
