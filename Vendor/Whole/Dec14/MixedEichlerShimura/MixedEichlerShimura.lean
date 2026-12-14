import Vendor.FLT.Definitions.Def_ModularCurve_CharLSpecialFibrePic0CommutingFamilyBridge
import Vendor.FLT.Definitions.Def_ModularCurve_HeckeModule
import Vendor.FLT.Definitions.Def_ModularCurve_ArithmeticGalois
import Definitions.Def_U64_ModularCurve_frobeniusQuadratic_JZero
import Theorems.Thm_RH_GluedGenus_ramanujan_ssGenus

/-!
# Eichler–Shimura in mixed characteristic

In characteristic `ℓ`, on `Pic⁰` of the modular curve of level `N`, Frobenius satisfies `Fr² − T_ℓ Fr + ℓ = 0`
(from `T_ℓ = Fr + Ver` and `Ver ∘ Fr = ℓ`). Over `ℚ̄`, on the `p`-power torsion of `J₀(N)`, Eichler–Shimura says that a
Frobenius `σ` at `ℓ ∤ Np` satisfies `σ² − T_ℓ σ + ℓ = 0` (`ModularCurve.FrobeniusQuadratic`). This module carries the first
to the second through a reduction of `J₀(N)` to the special fibre, in the FLT tree's own packaging
(`ModularCurve.SpecializationWitnessData`, `IsSpecialization`, `SpecialFibreRelation`), and puts the result on the
shtuka's Ramanujan bound (`RH.GluedGenus.ramanujan_ssGenus`).
-/

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

noncomputable section

namespace RH.MixedEichlerShimura

open ModularCurve AlgebraicCurve

/-! ## From a witness to a specialization, and from a specialization to Eichler–Shimura -/

section Transport

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable (N p : ℕ) (J : Type*) [AddCommGroup J] [Module HeckeAlg J]
  [DistribMulAction (L ≃ₐ[K] L) J]

/-- A map `sp : J →+ J'` that takes each Hecke generator `T_q` on `J` to an endomorphism `fam.T q` of `J'` is linear over
the whole Hecke algebra for the module structure `fam.module`. On the proof path it turns the generator clause of a
specialization witness into the `hecke_comm` clause of `IsSpecialization`. -/
theorem sp_smul_of_heckeGen {J' : Type*} [AddCommGroup J'] (fam : CommutingHeckeFamily J') (sp : J →+ J')
    (h : ∀ (q : Nat.Primes) (x : J), sp (heckeGen q • x) = fam.T q (sp x)) (T : HeckeAlg) (x : J) :
    letI := fam.module
    sp (T • x) = T • sp x := by
  let _ := fam.module
  induction T using MvPolynomial.induction_on generalizing x with
  | C a =>
    rw [eq_intCast MvPolynomial.C a, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]
  | add f g hf hg => rw [add_smul, map_add, hf, hg, add_smul]
  | mul_X f q hf =>
    rw [mul_smul, hf, mul_smul, ← heckeGen, h, fam.module_heckeGen_smul]

/-- A specialization witness at `(A, ℓ)` gives a specialization of `J` to the witness's `J'` (Hecke-equivariant,
inertia-invariant, Frobenius to `F`, injective on `p`-power torsion) on which `F² − T_ℓ F + ℓ = 0`. On the proof path it
is the step from the FLT tree's packaging `SpecializationWitnessData` to `SpecializationExists`. -/
theorem isSpecialization_of_witness {A : ValuationSubring L} {ℓ : ℕ} {hℓ : ℓ.Prime}
    (W : SpecializationWitnessData (K := K) (L := L) p J A ℓ hℓ) :
    letI := W.addCommGroup
    letI := W.fam.module
    IsSpecialization (K := K) (L := L) p J W.J' A ℓ W.sp W.F ∧ SpecialFibreRelation W.J' ℓ hℓ W.F := by
  let _ := W.addCommGroup
  let _ := W.fam.module
  refine ⟨⟨sp_smul_of_heckeGen J W.fam W.sp W.hecke_comm_gen, W.inertia_comm, W.frobenius_comm,
    W.injective_torsion⟩, fun y => ?_⟩
  convert W.relation y using 3
  exact W.fam.module_heckeGen_smul _ _

/-- If `J` has a specialization witness at every place `A` of `L` over every prime `ℓ ∤ Np`, then `J` has a
specialization there in the sense of `SpecializationExists`. On the proof path it feeds
`frobeniusQuadratic_of_specializationExists`. -/
theorem specializationExists_of_witness
    (hW : ∀ ℓ : ℕ, (hℓ : ℓ.Prime) → ¬ ℓ ∣ N * p → ∀ A : ValuationSubring L, A.LiesOverPrime ℓ →
      Nonempty (SpecializationWitnessData (K := K) (L := L) p J A ℓ hℓ)) :
    SpecializationExists (K := K) (L := L) N p J := by
  intro ℓ hℓ hdvd A hA
  obtain ⟨W⟩ := hW ℓ hℓ hdvd A hA
  let _ := W.addCommGroup
  let _ := W.fam.module
  exact ⟨W.J', W.addCommGroup, W.fam.module, W.sp, W.F, isSpecialization_of_witness p J W⟩

/-- **Eichler–Shimura from a special fibre.** If `J` specializes, at every place over every prime `ℓ ∤ Np`, to a group
`J'` on which `F² − T_ℓ F + ℓ = 0`, then on the `p`-power torsion of `J` every Frobenius `σ` at `ℓ` satisfies
`σ² − T_ℓ σ + ℓ = 0`. On the proof path it is the mixed-characteristic step: the relation proved in characteristic `ℓ`
becomes the relation on `J₀(N)` over `ℚ̄`. -/
theorem frobeniusQuadratic_of_specializationExists
    (h : SpecializationExists (K := K) (L := L) N p J) :
    FrobeniusQuadratic (K := K) (L := L) N p J := by
  intro ℓ hℓ hdvd A hA σ hσ x hx
  obtain ⟨J', _, _, sp, F, hsp, hrel⟩ := h ℓ hℓ hdvd A hA
  refine hsp.injective_torsion _ ?_ ?_
  · obtain ⟨n, hn⟩ := hx
    refine ⟨n, ?_⟩
    let f : J →+ J :=
      (DistribSMul.toAddMonoidHom J σ).comp (DistribSMul.toAddMonoidHom J σ)
        - (DistribSMul.toAddMonoidHom J (heckeGen ⟨ℓ, hℓ⟩)).comp (DistribSMul.toAddMonoidHom J σ)
        + ℓ • AddMonoidHom.id J
    have hf : f x = σ • σ • x - heckeGen ⟨ℓ, hℓ⟩ • (σ • x) + ℓ • x := rfl
    rw [← hf, ← map_nsmul, hn, map_zero]
  · simp only [map_add, map_sub, map_nsmul, hsp.hecke_comm, hsp.frobenius_comm σ hσ]
    exact hrel (sp x)

end Transport

/-! ## `J₀(N)` and its special fibre -/

attribute [local instance] heckeModuleBar

/-- **The reduction of `J₀(N)` at `ℓ` to the special fibre.** At a place `A` of `ℚ̄` over a prime `ℓ`: an algebraically
closed field `κ` of characteristic `ℓ` over which the modular function field of level `N` is a curve, a commuting family of
Hecke operators on `Pic⁰` of that curve whose `T_ℓ` is the curve's Hecke correspondence `Fr + Ver`, and a map
`sp : J₀(N) → Pic⁰` that commutes with the Hecke generators, is invariant under inertia at `A`, takes a Frobenius at `A`
to the Frobenius pushforward, and is injective on `p`-power torsion. On the proof path it is the one open input of
Eichler–Shimura on `J₀(N)`: the mixed-characteristic reduction, everything in characteristic `ℓ` being proved. -/
structure SpecialFibreReduction (N p ℓ : ℕ) [NeZero N] [Fact ℓ.Prime] (A : ValuationSubring (AlgebraicClosure ℚ)) where
  κ : Type
  [field : Field κ]
  [algClosed : IsAlgClosed κ]
  [charP : CharP κ ℓ]
  [curve : IsCurveOver κ (modularFunctionFieldC κ N)]
  data : ModularPolynomialData ℓ
  hKr : KroneckerCongruence ℓ data
  fam : CommutingHeckeFamily (Pic0 κ (modularFunctionFieldC κ N))
  fam_match : Pic0SpecialFibreCommutingFamilyMatch κ N data hKr fam
  sp : JZero N →+ Pic0 κ (modularFunctionFieldC κ N)
  hecke_comm_gen : ∀ (q : Nat.Primes) (x : JZero N), sp (heckeGen q • x) = fam.T q (sp x)
  inertia_comm : ∀ σ ∈ A.inertiaSubgroupIn ℚ, ∀ x : JZero N, sp (σ • x) = sp x
  frobenius_comm : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, A.IsFrobeniusAt σ ℓ →
    ∀ x : JZero N, sp (σ • x) = frobeniusPushforwardGeomLevelPic0OfIsCurveOver κ N data hKr (sp x)
  injective_torsion : ∀ x : JZero N, (∃ n : ℕ, p ^ n • x = 0) → sp x = 0 → x = 0

attribute [instance] SpecialFibreReduction.field SpecialFibreReduction.algClosed SpecialFibreReduction.charP
  SpecialFibreReduction.curve

/-- A reduction of `J₀(N)` to the special fibre is a specialization witness in the FLT tree's packaging, with
`J' = Pic⁰` of the curve in characteristic `ℓ`, `F` the Frobenius pushforward, and the relation `F² − T_ℓ F + ℓ = 0`
supplied by the characteristic-`ℓ` Eichler–Shimura of the FLT tree. On the proof path it is where the proved special-fibre
relation enters. -/
def SpecialFibreReduction.witness {N p ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {A : ValuationSubring (AlgebraicClosure ℚ)}
    (R : SpecialFibreReduction N p ℓ A) :
    SpecializationWitnessData (K := ℚ) (L := AlgebraicClosure ℚ) p (JZero N) A ℓ (Fact.out) where
  J' := Pic0 R.κ (modularFunctionFieldC R.κ N)
  fam := R.fam
  sp := R.sp
  F := frobeniusPushforwardGeomLevelPic0OfIsCurveOver R.κ N R.data R.hKr
  hecke_comm_gen := R.hecke_comm_gen
  inertia_comm := R.inertia_comm
  frobenius_comm := R.frobenius_comm
  injective_torsion := R.injective_torsion
  relation := specializationWitnessData_relation_of_commutingFamily R.κ N R.data R.hKr R.fam R.fam_match

/-- **Node: `J₀(N)` reduces at every good prime.** For every level `N`, every `p`, every prime `ℓ ∤ Np` and every place
`A` of `ℚ̄` over `ℓ`, `J₀(N)` has a reduction to the special fibre at `A` (`SpecialFibreReduction`). On the proof path it is
the open input that replaces the FLT statement `ModularCurve_frobeniusQuadratic_JZero` in the shtuka's Ramanujan bound. -/
def JZeroReduction : Prop :=
  ∀ (N p : ℕ) [NeZero N] (ℓ : ℕ) [Fact ℓ.Prime], ¬ ℓ ∣ N * p →
    ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime ℓ → Nonempty (SpecialFibreReduction N p ℓ A)

/-- **Eichler–Shimura on `J₀(N)` from the reduction.** Given `JZeroReduction`, the FLT statement
`ModularCurve_frobeniusQuadratic_JZero` holds: for every `N`, `p`, and Galois action commuting with the Hecke algebra, a
Frobenius at `ℓ ∤ Np` satisfies `σ² − T_ℓ σ + ℓ = 0` on the `p`-power torsion of `J₀(N)`. On the proof path it discharges
the hypothesis `hES` of `RH.GluedGenus.ramanujan_ssGenus`. -/
theorem frobeniusQuadratic_JZero_of_reduction (hR : JZeroReduction) :
    RHIntake.FLTInputs.ModularCurve_frobeniusQuadratic_JZero := by
  intro N p _ _ hsc
  refine frobeniusQuadratic_of_specializationExists N p (JZero N)
    (specializationExists_of_witness N p (JZero N) fun ℓ hℓ hdvd A hA => ?_)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨R⟩ := hR N p ℓ hdvd A hA
  exact ⟨R.witness⟩

/-! ## On the shtuka -/

open CerednikDrinfeld RHIntake.FLTInputs in
/-- **Ramanujan on the supersingular genus with Eichler–Shimura proved from the reduction.** The conclusion of
`RH.GluedGenus.ramanujan_ssGenus` (the gluing of `ssGenus` at `ℓ ≠ p` is a half-step family satisfying `Ramanujan`), with
the FLT statement `ModularCurve_frobeniusQuadratic_JZero` replaced by `JZeroReduction`. On the proof path it is the
shtuka's Ramanujan bound with Eichler–Shimura in characteristic `ℓ` proved and only its mixed-characteristic reduction open. -/
theorem ramanujan_ssGenus_of_reduction
    (hToric : ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC)
    (hComm : ModularCurve_heckeOperatorsCommuteBar)
    (hRed : JZeroReduction)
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
  RH.GluedGenus.ramanujan_ssGenus hToric hComm (frobeniusQuadratic_JZero_of_reduction hRed) hSMul hWeil hRedSmul
    hRedInj hRedIn hField hFrob hAlgCl hKrC hα hβ hCorr hWcomm hWexch hWpos hPD p A hA data hKr hlegs hw ℓ hℓp

end RH.MixedEichlerShimura
