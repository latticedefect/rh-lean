import Vendor.Whole.Dec15.CdData.HeClass
import Vendor.Whole.Dec15.CdData.HeSupersingular
import Vendor.Whole.Dec15.CdData.HePlace
import Vendor.Whole.Dec14.CdBalance.CdSSGenus
import Definitions.Def_U64_CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring

/-!
# The moduli-place form of the Čerednik–Drinfeld matching at level one, from FLT's matching

The Čerednik–Drinfeld chain (`RH.CdBalance.cd_ss_shtuka_ramanujan_maximal`, and the FLT tree's own
`ssFrobMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_forall_toValuationSubring_eq_comap_moduliPlace`) takes a
matching `e : ClassSet ≃ ssPlaces` with `he`: every isogeny `χ : X₁ → W` whose kernel ideal is in the class `x` puts
`e x` at the moduli place of `W`. The FLT tree's level-one matching statement
(`CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring`) gives `Φ₁` in the other
form: every curve `W` with `j(W) = Φ₁(x)(j)` receives an isogeny from `X₁` with kernel ideal in the class `x`.

* **the bridge** (`he_of_matching`): `Φ₁` satisfies `he`. For `χ : X₁ → W`, `W` is supersingular
  (`mem_ssJSet_of_isogeny`); its level-one moduli place `V` is a supersingular place with `V(j) = j(W)`
  (`exists_ssPlace_of_moduliPlace_one`); `V = Φ₁(x')` for some class `x'`, and the matching gives `χ' : X₁ → W` with
  kernel ideal in the class `x'`; two isogenies into `W` have kernel ideals in the same class
  (`classSet_eq_of_kernelIdealSet`), so `x' = x` and `Φ₁(x) = V`;
* **the door** (`cd_ss_shtuka_ramanujan_of_matching`): `cd_ss_shtuka_ramanujan_maximal` with `e` and `he` replaced by
  the FLT matching statement and finiteness of the class set. The Čerednik–Drinfeld shtuka on the supersingular genus,
  Ramanujan at every `ℓ ≠ q'`, then needs only the FLT tree's statements and the quaternion data (`hdef`, `γ`, the order).
-/

set_option autoImplicit false

noncomputable section

open QuaternionAlgebra RH.Thesis.Ricci.CMOrders IsDedekindDomain NumberField ModularCurve CerednikDrinfeld
open RH.CdBalance RHIntake.FLTInputs
open scoped Quaternion Pointwise TensorProduct

namespace RH.CdData

section Bridge

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]

/-- **The bridge.** A matching `Φ : ClassSet ≃ ssPlaces q' 1 κ` in the FLT tree's form (every `W` with
`j(W) = Φ(x)(j)` receives an isogeny from `X₁` with kernel ideal in the class `x`) has the moduli-place form: every
isogeny `χ : X₁ → W` with kernel ideal in the class `x` puts `Φ(x)` at the level-one moduli place of `W`. -/
theorem he_of_matching (q' : ℕ) [Fact q'.Prime] (X₁ : WeierstrassCurve κ) [X₁.IsElliptic]
    (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    {a b : ℚ} (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* ℍ[ℚ, a, b])
    (Φ : ClassSet (Submodule.finiteIdeleStabilizer Λ₁) ≃ ↥(ssPlaces q' 1 κ))
    (hΦ : ∀ (x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (W : WeierstrassCurve κ)
        [W.IsElliptic], W.j = ((Φ (ClassSet.mk _ x)).1).evalAt (jGeomGen κ 1) →
        ∃ χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W, χ ≠ 0 ∧
          ∃ d : (ℍ[ℚ, a, b])ˣ, θ₁ '' (WeierstrassCurve.kernelIdealSet κ X₁ W χ) =
            star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b])) :
    ∀ (x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
      (W : WeierstrassCurve κ) [W.IsElliptic]
      (χ : X₁.toAffine.Point →+ W.toAffine.Point),
      χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W → χ ≠ 0 →
      ∀ d : (ℍ[ℚ, a, b])ˣ, θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W χ =
        star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
      ∀ (W' : WeierstrassCurve κ) [W'.IsElliptic]
        (ψ : W.toAffine.Point →+ W'.toAffine.Point),
        ψ ∈ WeierstrassCurve.rationalHomSet κ W W' →
      ∀ (ψ' : W'.toAffine.Point →+ W.toAffine.Point),
        ψ' ∈ WeierstrassCurve.rationalHomSet κ W' W →
        ψ'.comp ψ = (1 : ℕ) • AddMonoidHom.id _ → ψ.comp ψ' = (1 : ℕ) • AddMonoidHom.id _ →
      θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W' (ψ.comp χ) =
        star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
      IsAddCyclic ψ.ker → Nat.card ψ.ker = 1 →
      (Φ (ClassSet.mk (Submodule.finiteIdeleStabilizer Λ₁) x)).1.toValuationSubring =
        (moduliPlace κ 1 W ψ.ker).toValuationSubring.comap
        (IntermediateField.inclusion (modularFunctionFieldC_le_full κ 1)).toRingHom := by
  intro x W _ χ hχ hχ0 d hd W' _ ψ hψ ψ' hψ' h1 h2 hd' hcyc hcard
  have hΛo := hΛ₁.isOrder
  have hssW : W.j ∈ ssJSet q' κ := mem_ssJSet_of_isogeny q' X₁ W hss χ hχ hχ0
  obtain ⟨V, hVss, hVval, hVj⟩ := exists_ssPlace_of_moduliPlace_one q' W hssW ψ.ker hcard
  obtain ⟨x', hx'⟩ := ClassSet.mk_surjective (Φ.symm ⟨V, hVss⟩)
  have hΦx' : Φ (ClassSet.mk _ x') = ⟨V, hVss⟩ := by
    rw [hx', Equiv.apply_symm_apply]
  obtain ⟨χ', hχ', hχ'0, d', hd''⟩ := hΦ x' W (by rw [hΦx']; exact hVj.symm)
  have hcls : ClassSet.mk (Submodule.finiteIdeleStabilizer Λ₁) x' =
      ClassSet.mk (Submodule.finiteIdeleStabilizer Λ₁) x :=
    classSet_eq_of_kernelIdealSet X₁ W Λ₁ hΛo.fg hΛo.spanTop θ₁ χ χ' hχ hχ0 hχ' hχ'0 x x' d d' hd hd''
  rw [← hcls, hΦx']
  exact hVval

end Bridge

section Door

variable {a b : ℚ}

set_option synthInstance.maxHeartbeats 1600000 in
set_option maxHeartbeats 4000000 in
open Classical in
/-- **The door.** `cd_ss_shtuka_ramanujan_maximal` with the matching `e`, `he` replaced by the FLT tree's level-one
matching statement and finiteness of the class set: on the quaternion data (`hdef`, a maximal order `Λ₁ = span ℤ v`
with Deuring's `X₁`, `θ₁`, and a global `γ` generating the prime above `q'`) and the FLT tree's statements, the
Čerednik–Drinfeld shtuka with the supersingular genus as moduli exists, and its moduli is Ramanujan at every `ℓ ≠ q'`. -/
theorem cd_ss_shtuka_ramanujan_of_matching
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
    (X₁ : WeierstrassCurve (IsLocalRing.ResidueField A)) [X₁.IsElliptic]
    (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (a b : ℚ) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring (IsLocalRing.ResidueField A) X₁) →+* ℍ[ℚ, a, b])
    (hθ₁ : Function.Injective θ₁) (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set ℍ[ℚ, a, b]))
    [Fintype ↥(ssPlaces q' 1 (IsLocalRing.ResidueField A))]
    [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ₁))]
    (hMatch : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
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
  obtain ⟨Φ, hΦ, -⟩ := hMatch q' X₁ hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ
  refine cd_ss_shtuka_ramanujan_maximal hToric hComm hES hSMul hWeil hRedSmul hRedInj hRedIn hField hFrob hAlgCl hKrC
    hα hβ hCorr hWcomm hWexch hWpos hPD q' A hA X₁ hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ Φ ?_ data hKr hlegs hw v hRv γ hq hγ
  refine he_of_matching q' X₁ hss Λ₁ hΛ₁ θ₁ Φ ?_
  intro x W _ hj
  exact (hΦ x W hj).1

end Door

end RH.CdData
