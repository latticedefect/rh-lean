import Vendor.Whole.Dec15.CdData.ClassFinite
import Vendor.Whole.Dec15.CdData.Families
import Vendor.Nov01.LevelInvolution
import Vendor.Nov01.Bridge167
import Vendor.Nov01.CMFrobFixed
import Vendor.Nov06.CosetConditions
import Vendor.Nov16.BrandtRamanujanFLT
import Vendor.Dec12.BrandtGenus
import Vendor.Dec12.ShtukaJoin
import Vendor.Dec12.HeckeJoin

/-!
# The older copies of the doors, without the class-set and `hdef` hypotheses

The `Vendor/Nov…` and `Vendor/Dec12` copies of the record's doors took `Fintype (ClassSet …)`, and the `CMFrobFixed` ones
`IsDefiniteRamifiedExactlyAt` on the families. Here each is restated without it:

* **finiteness from `finite_classSet_of_isOrder`** (the order is an Eichler order, a maximal order, or an intersection of
  two maximal orders, and `hdef` or `a, b < 0` makes the algebra definite):
  * the level involution: `levelHecke_sq_of_definite`, `levelHecke_mulVec_one_of_definite`, and their complex forms;
  * the bridge at `167`: `level_eq_frob167_of_definite`;
  * the Brandt–Ramanujan route: `brandt_ramanujan_of_flt_of_definite`;
  * the gluings: `frob_eq_heckeAt_brandtGenus_vendored_of_definite`, `hecke_eq_heckeAt_brandtGenus_vendored_of_definite`,
    `hecke_eq_heckeAt_brandtGenus_of_geom_vendored_of_definite`;
  * the genus: `heckeAt_brandtGenus_vendored_of_definite`, `mass_brandtGenus_vendored_of_definite`;
  * the Hecke law for forgetting the level: `heckeIncidence_forget_eichler_of_definite`;
* **`hdef` from the family theorems**: the CM fixed points `classSetHeckeMatrix_primeHeckeSet_one_one_Lam0_vendored_of_prime`,
  `_Lam1_…`, `frobOnPlacesGeomLevel_fixed_Lam0_vendored_of_prime`, `_Lam1_…`.

Where a statement mentions the class set's matrices, it is stated with the instance `fintypeClassSet`.
-/

set_option autoImplicit false

noncomputable section

open scoped Quaternion TensorProduct NumberField Pointwise

namespace RH.CdData

section LevelInv

open IsDedekindDomain QuaternionAlgebra CerednikDrinfeld
open scoped Matrix

variable {a b : ℚ}

/-- `RH.Thesis.Ricci.LevelInv.levelHecke_sq_vendored` with the class set finite by `finite_classSet_of_isOrder`. -/
theorem levelHecke_sq_of_definite
    {q' : ℕ}
    (hq' : q'.Prime)
    (hdef : IsDefiniteRamifiedExactlyAt a b q')
    {S : Submodule ℤ ℍ[ℚ, a, b]}
    {N : ℕ}
    (hS : IsEichlerOrder S N) :
    letI := fintypeClassSet hdef.1 hdef.2.1 S hS.isOrder
    ∀ [DecidableEq (ClassSet (Submodule.finiteIdeleStabilizer S))],
    classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S q') *
      classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S q') = 1 := by
  intro _
  let := fintypeClassSet hdef.1 hdef.2.1 S hS.isOrder
  exact RH.Thesis.Ricci.LevelInv.levelHecke_sq_vendored hq' hdef hS

/-- `RH.Thesis.Ricci.LevelInv.levelHecke_mulVec_one_vendored` with the class set finite by `finite_classSet_of_isOrder`. -/
theorem levelHecke_mulVec_one_of_definite
    {q' : ℕ}
    (hq' : q'.Prime)
    (hdef : IsDefiniteRamifiedExactlyAt a b q')
    {S : Submodule ℤ ℍ[ℚ, a, b]}
    {N : ℕ}
    (hS : IsEichlerOrder S N) :
    letI := fintypeClassSet hdef.1 hdef.2.1 S hS.isOrder
    classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S q') *ᵥ (fun _ => 1) =
      fun _ => 1 := by
  let := fintypeClassSet hdef.1 hdef.2.1 S hS.isOrder
  exact RH.Thesis.Ricci.LevelInv.levelHecke_mulVec_one_vendored hq' hdef hS

/-- `RH.Thesis.Ricci.LevelInv.levelHecke_sq_complex_vendored` with the class set finite by `finite_classSet_of_isOrder`. -/
theorem levelHecke_sq_complex_of_definite
    {q' : ℕ}
    (hq' : q'.Prime)
    (hdef : IsDefiniteRamifiedExactlyAt a b q')
    {S : Submodule ℤ ℍ[ℚ, a, b]}
    {N : ℕ}
    (hS : IsEichlerOrder S N) :
    letI := fintypeClassSet hdef.1 hdef.2.1 S hS.isOrder
    ∀ [DecidableEq (ClassSet (Submodule.finiteIdeleStabilizer S))],
    (classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S q')).map
        (Int.cast : ℤ → ℂ) *
      (classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S q')).map
        (Int.cast : ℤ → ℂ) = 1 := by
  intro _
  let := fintypeClassSet hdef.1 hdef.2.1 S hS.isOrder
  exact RH.Thesis.Ricci.LevelInv.levelHecke_sq_complex_vendored hq' hdef hS

/-- `RH.Thesis.Ricci.LevelInv.levelHecke_mulVec_one_complex_vendored` with the class set finite by `finite_classSet_of_isOrder`. -/
theorem levelHecke_mulVec_one_complex_of_definite
    {q' : ℕ}
    (hq' : q'.Prime)
    (hdef : IsDefiniteRamifiedExactlyAt a b q')
    {S : Submodule ℤ ℍ[ℚ, a, b]}
    {N : ℕ}
    (hS : IsEichlerOrder S N) :
    letI := fintypeClassSet hdef.1 hdef.2.1 S hS.isOrder
    (classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S q')).map
        (Int.cast : ℤ → ℂ) *ᵥ (fun _ => 1) = fun _ => 1 := by
  let := fintypeClassSet hdef.1 hdef.2.1 S hS.isOrder
  exact RH.Thesis.Ricci.LevelInv.levelHecke_mulVec_one_complex_vendored hq' hdef hS

end LevelInv

section Bridge

open IsDedekindDomain QuaternionAlgebra CerednikDrinfeld RH.Thesis.Ricci.CMOrders RH.Thesis.Ramanujan167
open RH.Thesis.Bridge167
open scoped Matrix

/-- `Bridge167.level_eq_frob167_vendored` with the class set finite by `finite_classSet_of_isOrder` (the bridge's `hdef`
and `hS`). -/
theorem level_eq_frob167_of_definite
    {a b : ℚ}
    {S : Submodule ℤ ℍ[ℚ, a, b]}
    (br : RH.Thesis.Bridge167.Bridge167 S) :
    letI := fintypeClassSet br.hdef.1 br.hdef.2.1 S br.hS.isOrder
    ∀ [DecidableEq (ClassSet (Submodule.finiteIdeleStabilizer S))] (_ : levelMat (S := S) * twoMat (S := S) = twoMat (S := S) * levelMat (S := S)) (_ : levelMat (S := S) ≠ 1),
    ∀ i j, levelMat (S := S) (br.e.symm i) (br.e.symm j) = frob167.permMatrix ℤ i j := by
  intro _ hcomm hne
  let := fintypeClassSet br.hdef.1 br.hdef.2.1 S br.hS.isOrder
  exact RH.Thesis.Bridge167.Bridge167.level_eq_frob167_vendored br hcomm hne

end Bridge

section Brandt

open IsDedekindDomain NumberField QuaternionAlgebra Matrix Polynomial ModularCurve CerednikDrinfeld
open RHIntake.FLTInputs

/-- `RHIntake.BrandtRamanujan.brandt_ramanujan_of_flt_vendored` with the class set finite by `finite_classSet_of_isOrder`. -/
theorem brandt_ramanujan_of_flt_of_definite
    (hDeuring : WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder)
    (hClass : CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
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
    (hAlgebraic : ValuationSubring_algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat.{0})
    (hFin : ModularCurve_ssPlaces_finite.{0})
    (hKr : ModularCurve_kroneckerCongruence)
    (hα : ModularCurve_heckeAlphaCIntegral_unconditional.{0})
    (hβ : ModularCurve_heckeBetaCIntegral_unconditional.{0})
    {a b : ℚ}
    (q : ℕ)
    [Fact q.Prime]
    (hdef : IsDefiniteRamifiedExactlyAt a b q)
    (Λ : Submodule ℤ ℍ[ℚ, a, b])
    (hΛ : IsMaximalOrder Λ) :
    letI := fintypeClassSet hdef.1 hdef.2.1 Λ hΛ.isOrder
    ∀ [DecidableEq (ClassSet (Submodule.finiteIdeleStabilizer Λ))] (ℓ : ℕ) (_ : ℓ.Prime) (_ : ℓ ≠ q) (v : ClassSet (Submodule.finiteIdeleStabilizer Λ) → ℂ) (_ : v ≠ 0) (μ : ℂ) (_ : ((CerednikDrinfeld.classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ)
        (primeHeckeSet Λ ℓ)).map (Int.cast : ℤ → ℂ)) *ᵥ v = μ • v) (_ : μ ≠ ((ℓ : ℂ) + 1)),
    ‖μ‖ ≤ 2 * Real.sqrt ℓ := by
  intro _ ℓ hℓ hℓq v hv μ hev hne
  let := fintypeClassSet hdef.1 hdef.2.1 Λ hΛ.isOrder
  exact RHIntake.BrandtRamanujan.brandt_ramanujan_of_flt_vendored hDeuring hClass hToric hComm hES hSMul hWeil hRedSmul hRedInj hRedIn hField hFrob hAlgCl hAlgebraic hFin hKr hα hβ q hdef Λ hΛ ℓ hℓ hℓq v hv μ hev hne

end Brandt

section Glued

open QuaternionAlgebra CerednikDrinfeld ModularCurve AlgebraicCurve

/-- `RH.GluedGenus.frob_eq_heckeAt_brandtGenus_vendored` with the class set finite by `finite_classSet_of_isOrder`. -/
theorem frob_eq_heckeAt_brandtGenus_vendored_of_definite
    {κ : Type}
    [Field κ]
    [IsAlgClosed κ]
    [DecidableEq κ]
    (q' : ℕ)
    [Fact q'.Prime]
    [CharP κ q']
    [Algebra (ZMod q') κ]
    [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ)
    [X₁.IsElliptic]
    (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (a b : ℚ)
    (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b])
    (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* ℍ[ℚ, a, b])
    (hθ₁ : Function.Injective θ₁)
    (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set ℍ[ℚ, a, b]))
    (N : ℕ)
    [NeZero N]
    (hq'N : ¬ q' ∣ N)
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hm : IsMaximalOrder (Submodule.conjByFiniteIdele Λ₁ m))
    (R : Submodule ℤ ℍ[ℚ, a, b])
    (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
    (hRN : R.toAddSubgroup.relIndex Λ₁.toAddSubgroup = N)
    (e : ClassSet (Submodule.finiteIdeleStabilizer R) ≃ ↥(ssPlaces q' N κ))
    (he : (∀ (x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (W : WeierstrassCurve κ) [W.IsElliptic]
        (χ : X₁.toAffine.Point →+ W.toAffine.Point), χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W → χ ≠ 0 →
        ∀ d : (ℍ[ℚ, a, b])ˣ, θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W χ =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        ∀ (W' : WeierstrassCurve κ) [W'.IsElliptic] (ψ : W.toAffine.Point →+ W'.toAffine.Point),
          ψ ∈ WeierstrassCurve.rationalHomSet κ W W' →
        ∀ (ψ' : W'.toAffine.Point →+ W.toAffine.Point), ψ' ∈ WeierstrassCurve.rationalHomSet κ W' W →
          ψ'.comp ψ = (N : ℕ) • AddMonoidHom.id _ → ψ.comp ψ' = (N : ℕ) • AddMonoidHom.id _ →
        θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W' (ψ.comp χ) =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ (x * m) : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        IsAddCyclic ψ.ker → Nat.card ψ.ker = N →
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) x)).1.toValuationSubring =
          (moduliPlace κ N W ψ.ker).toValuationSubring.comap
            (IntermediateField.inclusion (modularFunctionFieldC_le_full κ N)).toRingHom))
    (data : ModularPolynomialData q')
    (hKr : KroneckerCongruence q' data) :
    letI := fintypeClassSet hdef.1 hdef.2.1 R (by rw [hR]; exact hΛ₁.isOrder.inf hm.isOrder)
    ((ssFrobMatrixC q' κ N data hKr).submatrix e e).map (Int.cast : ℤ → ℚ) =
      RH.GluedGenus.heckeAt (RH.GluedGenus.brandtGenus R) q' := by
  let := fintypeClassSet hdef.1 hdef.2.1 R (by rw [hR]; exact hΛ₁.isOrder.inf hm.isOrder)
  exact RH.GluedGenus.frob_eq_heckeAt_brandtGenus_vendored q' X₁ hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ N hq'N m hm₁ hmN hm R hR hRN e he data hKr

/-- `RH.GluedGenus.hecke_eq_heckeAt_brandtGenus_vendored` with the class set finite by `finite_classSet_of_isOrder`. -/
theorem hecke_eq_heckeAt_brandtGenus_vendored_of_definite
    {κ : Type}
    [Field κ]
    [IsAlgClosed κ]
    [DecidableEq κ]
    (q' : ℕ)
    [Fact q'.Prime]
    [CharP κ q']
    [Algebra (ZMod q') κ]
    [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ)
    [X₁.IsElliptic]
    (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (a b : ℚ)
    (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b])
    (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* ℍ[ℚ, a, b])
    (hθ₁ : Function.Injective θ₁)
    (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set ℍ[ℚ, a, b]))
    (N : ℕ)
    [NeZero N]
    (hq'N : ¬ q' ∣ N)
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hm : IsMaximalOrder (Submodule.conjByFiniteIdele Λ₁ m))
    (R : Submodule ℤ ℍ[ℚ, a, b])
    (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
    (hRN : R.toAddSubgroup.relIndex Λ₁.toAddSubgroup = N)
    (e : ClassSet (Submodule.finiteIdeleStabilizer R) ≃ ↥(ssPlaces q' N κ))
    (he : (∀ (x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (W : WeierstrassCurve κ) [W.IsElliptic]
        (χ : X₁.toAffine.Point →+ W.toAffine.Point), χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W → χ ≠ 0 →
        ∀ d : (ℍ[ℚ, a, b])ˣ, θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W χ =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        ∀ (W' : WeierstrassCurve κ) [W'.IsElliptic] (ψ : W.toAffine.Point →+ W'.toAffine.Point),
          ψ ∈ WeierstrassCurve.rationalHomSet κ W W' →
        ∀ (ψ' : W'.toAffine.Point →+ W.toAffine.Point), ψ' ∈ WeierstrassCurve.rationalHomSet κ W' W →
          ψ'.comp ψ = (N : ℕ) • AddMonoidHom.id _ → ψ.comp ψ' = (N : ℕ) • AddMonoidHom.id _ →
        θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W' (ψ.comp χ) =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ (x * m) : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        IsAddCyclic ψ.ker → Nat.card ψ.ker = N →
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) x)).1.toValuationSubring =
          (moduliPlace κ N W ψ.ker).toValuationSubring.comap
            (IntermediateField.inclusion (modularFunctionFieldC_le_full κ N)).toRingHom))
    (ℓ : ℕ)
    [Fact ℓ.Prime]
    [NeZero ℓ]
    (hℓq' : ℓ ≠ q')
    (hℓN : ¬ ℓ ∣ N)
    (hα : (heckeAlphaC κ N ℓ).toRingHom.IsIntegral)
    (hβ : (heckeBetaC κ N ℓ).toRingHom.IsIntegral)
    (hL4 : ∃ s : Fin (ℓ + 1) → (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
      (∀ i, s i ∈ primeHeckeSet R ℓ) ∧ Function.Injective (fun i => (s i :
        (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ Submodule.finiteIdeleStabilizer R)))
    (hG : HeckeMatch.GeomFibreCount q' κ N ℓ hα hβ) :
    letI := fintypeClassSet hdef.1 hdef.2.1 R (by rw [hR]; exact hΛ₁.isOrder.inf hm.isOrder)
    ((ssHeckeMatrixC q' κ N ℓ hα hβ).submatrix e e).map (Int.cast : ℤ → ℚ) =
      RH.GluedGenus.heckeAt (RH.GluedGenus.brandtGenus R) ℓ := by
  let := fintypeClassSet hdef.1 hdef.2.1 R (by rw [hR]; exact hΛ₁.isOrder.inf hm.isOrder)
  exact RH.GluedGenus.hecke_eq_heckeAt_brandtGenus_vendored q' X₁ hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ N hq'N m hm₁ hmN hm R hR hRN e he ℓ hℓq' hℓN hα hβ hL4 hG

/-- `RH.GluedGenus.hecke_eq_heckeAt_brandtGenus_of_geom_vendored` with the class set finite by `finite_classSet_of_isOrder`. -/
theorem hecke_eq_heckeAt_brandtGenus_of_geom_vendored_of_definite
    {κ : Type}
    [Field κ]
    [IsAlgClosed κ]
    [DecidableEq κ]
    (q' : ℕ)
    [Fact q'.Prime]
    [CharP κ q']
    [Algebra (ZMod q') κ]
    [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ)
    [X₁.IsElliptic]
    (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (a b : ℚ)
    (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b])
    (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* ℍ[ℚ, a, b])
    (hθ₁ : Function.Injective θ₁)
    (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set ℍ[ℚ, a, b]))
    (N : ℕ)
    [NeZero N]
    (hq'N : ¬ q' ∣ N)
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hm : IsMaximalOrder (Submodule.conjByFiniteIdele Λ₁ m))
    (R : Submodule ℤ ℍ[ℚ, a, b])
    (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
    (hRN : R.toAddSubgroup.relIndex Λ₁.toAddSubgroup = N)
    (e : ClassSet (Submodule.finiteIdeleStabilizer R) ≃ ↥(ssPlaces q' N κ))
    (he : (∀ (x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (W : WeierstrassCurve κ) [W.IsElliptic]
        (χ : X₁.toAffine.Point →+ W.toAffine.Point), χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W → χ ≠ 0 →
        ∀ d : (ℍ[ℚ, a, b])ˣ, θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W χ =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        ∀ (W' : WeierstrassCurve κ) [W'.IsElliptic] (ψ : W.toAffine.Point →+ W'.toAffine.Point),
          ψ ∈ WeierstrassCurve.rationalHomSet κ W W' →
        ∀ (ψ' : W'.toAffine.Point →+ W.toAffine.Point), ψ' ∈ WeierstrassCurve.rationalHomSet κ W' W →
          ψ'.comp ψ = (N : ℕ) • AddMonoidHom.id _ → ψ.comp ψ' = (N : ℕ) • AddMonoidHom.id _ →
        θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W' (ψ.comp χ) =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ (x * m) : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        IsAddCyclic ψ.ker → Nat.card ψ.ker = N →
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) x)).1.toValuationSubring =
          (moduliPlace κ N W ψ.ker).toValuationSubring.comap
            (IntermediateField.inclusion (modularFunctionFieldC_le_full κ N)).toRingHom))
    (ℓ : ℕ)
    [Fact ℓ.Prime]
    [NeZero ℓ]
    (hℓq' : ℓ ≠ q')
    (hℓN : ¬ ℓ ∣ N)
    (hα : (heckeAlphaC κ N ℓ).toRingHom.IsIntegral)
    (hβ : (heckeBetaC κ N ℓ).toRingHom.IsIntegral)
    (hG : HeckeMatch.GeomFibreCount q' κ N ℓ hα hβ) :
    letI := fintypeClassSet hdef.1 hdef.2.1 R (by rw [hR]; exact hΛ₁.isOrder.inf hm.isOrder)
    ((ssHeckeMatrixC q' κ N ℓ hα hβ).submatrix e e).map (Int.cast : ℤ → ℚ) =
      RH.GluedGenus.heckeAt (RH.GluedGenus.brandtGenus R) ℓ := by
  let := fintypeClassSet hdef.1 hdef.2.1 R (by rw [hR]; exact hΛ₁.isOrder.inf hm.isOrder)
  exact RH.GluedGenus.hecke_eq_heckeAt_brandtGenus_of_geom_vendored q' X₁ hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ N hq'N m hm₁ hmN hm R hR hRN e he ℓ hℓq' hℓN hα hβ hG

end Glued

section Genus

open IsDedekindDomain NumberField QuaternionAlgebra CerednikDrinfeld RH.GluedGenus

variable {a b : ℚ}

/-- `RH.GluedGenus.heckeAt_brandtGenus_vendored` for an order of a definite algebra, with the genus finite by
`finite_classSet_of_isOrder`. -/
theorem heckeAt_brandtGenus_vendored_of_definite
    (ha : a < 0) (hb : b < 0) (R : Submodule ℤ ℍ[ℚ, a, b]) (hR : IsOrder R) :
    letI := fintypeClassSet ha hb R hR
    ∀ (p : ℕ) (i j : ClassSet (Submodule.finiteIdeleStabilizer R)),
    heckeAt (brandtGenus R) p i j =
      ((classSetHeckeMatrix (Submodule.finiteIdeleStabilizer R) (primeHeckeSet R p) i j : ℤ) : ℚ) := by
  intro p i j
  let := fintypeClassSet ha hb R hR
  exact RH.GluedGenus.heckeAt_brandtGenus_vendored R p i j

/-- `RH.GluedGenus.mass_brandtGenus_vendored` for an order of a definite algebra, with the genus finite by
`finite_classSet_of_isOrder`. -/
theorem mass_brandtGenus_vendored_of_definite
    (ha : a < 0) (hb : b < 0) (R : Submodule ℤ ℍ[ℚ, a, b]) (hR : IsOrder R) :
    letI := fintypeClassSet ha hb R hR
    mass (brandtGenus R) =
      ∑ i : ClassSet (Submodule.finiteIdeleStabilizer R),
        1 / ((classWeight (Submodule.finiteIdeleStabilizer R) R i : ℕ) : ℚ) := by
  let := fintypeClassSet ha hb R hR
  exact RH.GluedGenus.mass_brandtGenus_vendored R

end Genus

section Coset

open IsDedekindDomain NumberField QuaternionAlgebra Submodule RH.FLTLaws

variable {a b : ℚ}

/-- `RH.FLTLaws.heckeIncidence_forget_eichler_vendored` on a definite algebra, with the class set of `Λ'` finite by
`finite_classSet_of_isOrder`. -/
theorem heckeIncidence_forget_eichler_of_definite
    (ha : a < 0) (hb : b < 0) (Λ' R : Submodule ℤ ℍ[ℚ, a, b])
    (hle : Λ' ≤ R)
    (hfg' : Λ'.FG)
    (hfg : R.FG)
    (hspan' : Submodule.span ℚ (Λ' : Set ℍ[ℚ, a, b]) = ⊤)
    (hone' : (1 : ℍ[ℚ, a, b]) ∈ Λ')
    (hmul' : ∀ x ∈ Λ', ∀ y ∈ Λ', x * y ∈ Λ')
    (hmulR : ∀ x ∈ R, ∀ y ∈ R, x * y ∈ R)
    (N ℓ : ℕ)
    (hN : ∀ z ∈ R, (N : ℤ) • z ∈ Λ')
    (hcop : ∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal → (N : 𝓞 ℚ) ∉ v.asIdeal)
    (x : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ)
    (y : ClassSet (finiteIdeleStabilizer R)) :
    letI := fintypeClassSet ha hb Λ' ⟨hone', fun x y hx hy => hmul' x hx y hy, hspan', hfg'⟩
    ∀ [DecidableEq (ClassSet (finiteIdeleStabilizer R))] [∀ y', Finite (HeckeIncidence (finiteIdeleStabilizer Λ') (primeHeckeSet Λ' ℓ) x y')],
    Nat.card (HeckeIncidence (finiteIdeleStabilizer R) (primeHeckeSet R ℓ) x y) =
      ∑ y' : {y' : ClassSet (finiteIdeleStabilizer Λ') //
          ClassSet.map (stabilizer_le Λ' R hle hfg hspan' hone' hmulR) y' = y},
        Nat.card (HeckeIncidence (finiteIdeleStabilizer Λ') (primeHeckeSet Λ' ℓ) x y'.1) := by
  intro _ _
  let := fintypeClassSet ha hb Λ' ⟨hone', fun x y hx hy => hmul' x hx y hy, hspan', hfg'⟩
  exact RH.FLTLaws.heckeIncidence_forget_eichler_vendored Λ' R hle hfg' hfg hspan' hone' hmul' hmulR N ℓ hN hcop x y

end Coset

section CM

open IsDedekindDomain QuaternionAlgebra CerednikDrinfeld RH.Thesis.Ricci.CMOrders RH.Thesis.Ricci.FLTAtkinLehner
open ModularCurve AlgebraicCurve

/-- `RH.Thesis.Ricci.CMFrob.classSetHeckeMatrix_primeHeckeSet_one_one_Lam0_vendored` with `hdef` discharged by the family theorem. -/
theorem classSetHeckeMatrix_primeHeckeSet_one_one_Lam0_vendored_of_prime
    (k : ℤ)
    (p : ℕ)
    (hp : (p : ℤ) = 3 * k + 2)
    (hpp : p.Prime)
    (hp2 : p ≠ 2)
    {N : ℕ}
    (hS : IsEichlerOrder (Lam0 k) N) :
    classSetHeckeMatrix (Submodule.finiteIdeleStabilizer (Lam0 k)) (primeHeckeSet (Lam0 k) p)
      (ClassSet.mk (Submodule.finiteIdeleStabilizer (Lam0 k)) 1)
      (ClassSet.mk (Submodule.finiteIdeleStabilizer (Lam0 k)) 1) = 1 := by
  have hdef : IsDefiniteRamifiedExactlyAt (-3) (-(3 * (k : ℚ) + 2)) p := by
    rw [show (3 * (k : ℚ) + 2) = (p : ℚ) by exact_mod_cast hp.symm]
    exact isDefiniteRamifiedExactlyAt_neg_three_family p hpp (by omega) hp2
  exact RH.Thesis.Ricci.CMFrob.classSetHeckeMatrix_primeHeckeSet_one_one_Lam0_vendored k p hp hpp hp2 hdef hS

/-- `RH.Thesis.Ricci.CMFrob.classSetHeckeMatrix_primeHeckeSet_one_one_Lam1_vendored` with `hdef` discharged by the family theorem. -/
theorem classSetHeckeMatrix_primeHeckeSet_one_one_Lam1_vendored_of_prime
    (k : ℤ)
    (p : ℕ)
    (hp : (p : ℤ) = 4 * k + 3)
    (hpp : p.Prime)
    {N : ℕ}
    (hS : IsEichlerOrder (Lam1 k) N) :
    classSetHeckeMatrix (Submodule.finiteIdeleStabilizer (Lam1 k)) (primeHeckeSet (Lam1 k) p)
      (ClassSet.mk (Submodule.finiteIdeleStabilizer (Lam1 k)) 1)
      (ClassSet.mk (Submodule.finiteIdeleStabilizer (Lam1 k)) 1) = 1 := by
  have hdef : IsDefiniteRamifiedExactlyAt (-1) (-(4 * (k : ℚ) + 3)) p := by
    rw [show (4 * (k : ℚ) + 3) = (p : ℚ) by exact_mod_cast hp.symm]
    exact isDefiniteRamifiedExactlyAt_neg_one_family p hpp (by omega)
  exact RH.Thesis.Ricci.CMFrob.classSetHeckeMatrix_primeHeckeSet_one_one_Lam1_vendored k p hp hpp hdef hS

set_option synthInstance.maxHeartbeats 1600000 in
set_option maxHeartbeats 4000000 in
/-- `RH.Thesis.Ricci.CMFrob.frobOnPlacesGeomLevel_fixed_Lam0_vendored` with `hdef` discharged by the family theorem. -/
theorem frobOnPlacesGeomLevel_fixed_Lam0_vendored_of_prime
    (k : ℤ)
    {κ : Type}
    [Field κ]
    [IsAlgClosed κ]
    [DecidableEq κ]
    (q' : ℕ)
    [Fact q'.Prime]
    (hq' : (q' : ℤ) = 3 * k + 2)
    (hq'2 : q' ≠ 2)
    [CharP κ q']
    [Algebra (ZMod q') κ]
    [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ)
    [X₁.IsElliptic]
    (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (Λ₁ : Submodule ℤ (BA k))
    (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* (BA k))
    (hθ₁ : Function.Injective θ₁)
    (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set (BA k)))
    (N : ℕ)
    [NeZero N]
    (hq'N : ¬ q' ∣ N)
    (m : (BA k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (BA k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (BA k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (BA k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (BA k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hm : IsMaximalOrder (Submodule.conjByFiniteIdele Λ₁ m))
    (R : Submodule ℤ (BA k))
    (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
    (hRN : R.toAddSubgroup.relIndex Λ₁.toAddSubgroup = N)
    (e : ClassSet (Submodule.finiteIdeleStabilizer R) ≃ ↥(ssPlaces q' N κ))
    (he : (∀ (x : (BA k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (W : WeierstrassCurve κ) [W.IsElliptic]
        (χ : X₁.toAffine.Point →+ W.toAffine.Point), χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W → χ ≠ 0 →
        ∀ d : (BA k)ˣ, θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W χ =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ (BA k)) : Set (BA k)) →
        ∀ (W' : WeierstrassCurve κ) [W'.IsElliptic] (ψ : W.toAffine.Point →+ W'.toAffine.Point),
          ψ ∈ WeierstrassCurve.rationalHomSet κ W W' →
        ∀ (ψ' : W'.toAffine.Point →+ W.toAffine.Point), ψ' ∈ WeierstrassCurve.rationalHomSet κ W' W →
          ψ'.comp ψ = (N : ℕ) • AddMonoidHom.id _ → ψ.comp ψ' = (N : ℕ) • AddMonoidHom.id _ →
        θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W' (ψ.comp χ) =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ (x * m) : Submodule ℤ (BA k)) : Set (BA k)) →
        IsAddCyclic ψ.ker → Nat.card ψ.ker = N →
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) x)).1.toValuationSubring =
          (moduliPlace κ N W ψ.ker).toValuationSubring.comap
            (IntermediateField.inclusion (modularFunctionFieldC_le_full κ N)).toRingHom))
    (data : ModularPolynomialData q')
    (hKr : KroneckerCongruence q' data)
    (hRL : R = Lam0 k) :
    frobOnPlacesGeomLevel κ N data hKr (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) 1)).1 =
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) 1)).1 ∧
      ssFrobMatrixC q' κ N data hKr (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) 1))
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) 1)) = 1 := by
  have hdef : IsDefiniteRamifiedExactlyAt (-3) (-(3 * (k : ℚ) + 2)) q' := by
    rw [show (3 * (k : ℚ) + 2) = (q' : ℚ) by exact_mod_cast hq'.symm]
    exact isDefiniteRamifiedExactlyAt_neg_three_family q' Fact.out (by omega) hq'2
  exact RH.Thesis.Ricci.CMFrob.frobOnPlacesGeomLevel_fixed_Lam0_vendored k q' hq' hq'2 X₁ hss hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ N hq'N m hm₁ hmN hm R hR hRN e he data hKr hRL

set_option synthInstance.maxHeartbeats 1600000 in
set_option maxHeartbeats 4000000 in
/-- `RH.Thesis.Ricci.CMFrob.frobOnPlacesGeomLevel_fixed_Lam1_vendored` with `hdef` discharged by the family theorem. -/
theorem frobOnPlacesGeomLevel_fixed_Lam1_vendored_of_prime
    (k : ℤ)
    {κ : Type}
    [Field κ]
    [IsAlgClosed κ]
    [DecidableEq κ]
    (q' : ℕ)
    [Fact q'.Prime]
    (hq' : (q' : ℤ) = 4 * k + 3)
    [CharP κ q']
    [Algebra (ZMod q') κ]
    [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ)
    [X₁.IsElliptic]
    (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (Λ₁ : Submodule ℤ (BB k))
    (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* (BB k))
    (hθ₁ : Function.Injective θ₁)
    (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set (BB k)))
    (N : ℕ)
    [NeZero N]
    (hq'N : ¬ q' ∣ N)
    (m : (BB k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (BB k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (BB k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (BB k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (BB k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hm : IsMaximalOrder (Submodule.conjByFiniteIdele Λ₁ m))
    (R : Submodule ℤ (BB k))
    (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
    (hRN : R.toAddSubgroup.relIndex Λ₁.toAddSubgroup = N)
    (e : ClassSet (Submodule.finiteIdeleStabilizer R) ≃ ↥(ssPlaces q' N κ))
    (he : (∀ (x : (BB k ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (W : WeierstrassCurve κ) [W.IsElliptic]
        (χ : X₁.toAffine.Point →+ W.toAffine.Point), χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W → χ ≠ 0 →
        ∀ d : (BB k)ˣ, θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W χ =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ (BB k)) : Set (BB k)) →
        ∀ (W' : WeierstrassCurve κ) [W'.IsElliptic] (ψ : W.toAffine.Point →+ W'.toAffine.Point),
          ψ ∈ WeierstrassCurve.rationalHomSet κ W W' →
        ∀ (ψ' : W'.toAffine.Point →+ W.toAffine.Point), ψ' ∈ WeierstrassCurve.rationalHomSet κ W' W →
          ψ'.comp ψ = (N : ℕ) • AddMonoidHom.id _ → ψ.comp ψ' = (N : ℕ) • AddMonoidHom.id _ →
        θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W' (ψ.comp χ) =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ (x * m) : Submodule ℤ (BB k)) : Set (BB k)) →
        IsAddCyclic ψ.ker → Nat.card ψ.ker = N →
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) x)).1.toValuationSubring =
          (moduliPlace κ N W ψ.ker).toValuationSubring.comap
            (IntermediateField.inclusion (modularFunctionFieldC_le_full κ N)).toRingHom))
    (data : ModularPolynomialData q')
    (hKr : KroneckerCongruence q' data)
    (hRL : R = Lam1 k) :
    frobOnPlacesGeomLevel κ N data hKr (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) 1)).1 =
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) 1)).1 ∧
      ssFrobMatrixC q' κ N data hKr (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) 1))
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) 1)) = 1 := by
  have hdef : IsDefiniteRamifiedExactlyAt (-1) (-(4 * (k : ℚ) + 3)) q' := by
    rw [show (4 * (k : ℚ) + 3) = (q' : ℚ) by exact_mod_cast hq'.symm]
    exact isDefiniteRamifiedExactlyAt_neg_one_family q' Fact.out (by omega)
  exact RH.Thesis.Ricci.CMFrob.frobOnPlacesGeomLevel_fixed_Lam1_vendored k q' hq' X₁ hss hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ N hq'N m hm₁ hmN hm R hR hRN e he data hKr hRL

end CM

end RH.CdData
