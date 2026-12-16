import Vendor.Whole.Dec15.CdData.ClassFinite
import Vendor.Whole.Dec15.CdData.CdInstances
import Theorems.Thm_RH_GluedGenus_frob_eq_heckeAt_brandtGenus
import Theorems.Thm_RH_GluedGenus_hecke_eq_heckeAt_brandtGenus
import Theorems.Thm_RH_GluedGenus_hecke_eq_heckeAt_brandtGenus_of_geom
import Theorems.Thm_RH_GluedGenus_heckeAt_brandtGenus
import Theorems.Thm_RH_GluedGenus_mass_brandtGenus

/-!
# The doors without the finiteness hypothesis on the class set

`finite_classSet_of_isOrder` (every order of a definite quaternion algebra has a finite class set) discharges the
`Fintype (ClassSet …)` instance that these doors took:

* **the Brandt genus** (`heckeAt_brandtGenus_of_definite`, `mass_brandtGenus_of_definite`): the gluing operators and the
  mass of `brandtGenus R`, for every order `R` of a definite algebra;
* **the gluing at `q'` and at `ℓ`** (`frob_eq_heckeAt_brandtGenus_of_definite`, `hecke_eq_heckeAt_brandtGenus_of_definite`,
  `hecke_eq_heckeAt_brandtGenus_of_geom_of_definite`): the Eichler order `R = Λ₁ ⊓ Λ₁^m` is an order (`IsOrder.inf`) and
  `hdef` makes the algebra definite;
* **the Čerednik–Drinfeld shtuka** (`cd_ss_shtuka_ramanujan_of_matching_definite`, `_of_deuring_definite`).

Where a conclusion mentions the genus, it is stated with the instance `fintypeClassSet`; any two `Fintype` instances
agree.
-/

set_option autoImplicit false

noncomputable section

open QuaternionAlgebra RH.Thesis.Ricci.CMOrders IsDedekindDomain NumberField ModularCurve CerednikDrinfeld
open AlgebraicCurve RH.CdBalance RHIntake.FLTInputs RH.GluedGenus
open scoped Quaternion Pointwise TensorProduct

namespace RH.CdData

section Genus

variable {a b : ℚ}

/-- **The gluing operator of the quaternion genus is the Brandt matrix**, for every order `R` of a definite algebra:
`RH.GluedGenus.heckeAt_brandtGenus` with the genus finite by `finite_classSet_of_isOrder`. -/
theorem heckeAt_brandtGenus_of_definite (ha : a < 0) (hb : b < 0) (R : Submodule ℤ ℍ[ℚ, a, b]) (hR : IsOrder R)
    (p : ℕ) (i j : ClassSet (Submodule.finiteIdeleStabilizer R)) :
    letI := fintypeClassSet ha hb R hR
    heckeAt (brandtGenus R) p i j =
      ((classSetHeckeMatrix (Submodule.finiteIdeleStabilizer R) (primeHeckeSet R p) i j : ℤ) : ℚ) := by
  let := fintypeClassSet ha hb R hR
  exact RH.GluedGenus.heckeAt_brandtGenus R p i j

/-- **Eichler's mass of the quaternion genus**, for every order `R` of a definite algebra: `RH.GluedGenus.mass_brandtGenus`
with the genus finite by `finite_classSet_of_isOrder`. -/
theorem mass_brandtGenus_of_definite (ha : a < 0) (hb : b < 0) (R : Submodule ℤ ℍ[ℚ, a, b]) (hR : IsOrder R) :
    letI := fintypeClassSet ha hb R hR
    mass (brandtGenus R) =
      ∑ i : ClassSet (Submodule.finiteIdeleStabilizer R),
        1 / ((classWeight (Submodule.finiteIdeleStabilizer R) R i : ℕ) : ℚ) := by
  let := fintypeClassSet ha hb R hR
  exact RH.GluedGenus.mass_brandtGenus R

end Genus

section Gluing

/-- **Frobenius is the gluing at `q'`, with no finiteness hypothesis.** `RH.GluedGenus.frob_eq_heckeAt_brandtGenus` with the
class set of the Eichler order `R` finite by `finite_classSet_of_isOrder` (`R = Λ₁ ⊓ Λ₁^m` is an order and the algebra is
definite). -/
theorem frob_eq_heckeAt_brandtGenus_of_definite
    {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ] [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ) [X₁.IsElliptic] (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (a b : ℚ) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* ℍ[ℚ, a, b])
    (hθ₁ : Function.Injective θ₁) (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set ℍ[ℚ, a, b]))
    (N : ℕ) [NeZero N] (hq'N : ¬ q' ∣ N)
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hm : IsMaximalOrder (Submodule.conjByFiniteIdele Λ₁ m))
    (R : Submodule ℤ ℍ[ℚ, a, b]) (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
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
    (data : ModularPolynomialData q') (hKr : KroneckerCongruence q' data) :
    letI := fintypeClassSet hdef.1 hdef.2.1 R (by rw [hR]; exact hΛ₁.isOrder.inf hm.isOrder)
    ((ssFrobMatrixC q' κ N data hKr).submatrix e e).map (Int.cast : ℤ → ℚ) =
      RH.GluedGenus.heckeAt (RH.GluedGenus.brandtGenus R) q' := by
  let := fintypeClassSet hdef.1 hdef.2.1 R (by rw [hR]; exact hΛ₁.isOrder.inf hm.isOrder)
  exact RH.GluedGenus.frob_eq_heckeAt_brandtGenus q' X₁ hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ N hq'N m hm₁ hmN hm R hR hRN e he data hKr

/-- **The supersingular Hecke correspondence is the gluing at `ℓ`, with no finiteness hypothesis.**
`RH.GluedGenus.hecke_eq_heckeAt_brandtGenus` with the class set of `R` finite by `finite_classSet_of_isOrder`. -/
theorem hecke_eq_heckeAt_brandtGenus_of_definite
    {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ] [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ) [X₁.IsElliptic] (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (a b : ℚ) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* ℍ[ℚ, a, b])
    (hθ₁ : Function.Injective θ₁) (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set ℍ[ℚ, a, b]))
    (N : ℕ) [NeZero N] (hq'N : ¬ q' ∣ N)
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hm : IsMaximalOrder (Submodule.conjByFiniteIdele Λ₁ m))
    (R : Submodule ℤ ℍ[ℚ, a, b]) (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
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
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ] (hℓq' : ℓ ≠ q') (hℓN : ¬ ℓ ∣ N)
    (hα : (heckeAlphaC κ N ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ N ℓ).toRingHom.IsIntegral)
    (hL4 : ∃ s : Fin (ℓ + 1) → (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
      (∀ i, s i ∈ primeHeckeSet R ℓ) ∧ Function.Injective (fun i => (s i :
        (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ Submodule.finiteIdeleStabilizer R)))
    (hG : HeckeMatch.GeomFibreCount q' κ N ℓ hα hβ) :
    letI := fintypeClassSet hdef.1 hdef.2.1 R (by rw [hR]; exact hΛ₁.isOrder.inf hm.isOrder)
    ((ssHeckeMatrixC q' κ N ℓ hα hβ).submatrix e e).map (Int.cast : ℤ → ℚ) =
      RH.GluedGenus.heckeAt (RH.GluedGenus.brandtGenus R) ℓ := by
  let := fintypeClassSet hdef.1 hdef.2.1 R (by rw [hR]; exact hΛ₁.isOrder.inf hm.isOrder)
  exact RH.GluedGenus.hecke_eq_heckeAt_brandtGenus q' X₁ hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ N hq'N m hm₁ hmN hm R hR hRN e he ℓ hℓq' hℓN hα hβ hL4 hG

/-- **The gluing at `ℓ` with (L4) supplied, with no finiteness hypothesis.**
`RH.GluedGenus.hecke_eq_heckeAt_brandtGenus_of_geom` with the class set of `R` finite by `finite_classSet_of_isOrder`. -/
theorem hecke_eq_heckeAt_brandtGenus_of_geom_of_definite
    {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ] [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ) [X₁.IsElliptic] (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (a b : ℚ) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* ℍ[ℚ, a, b])
    (hθ₁ : Function.Injective θ₁) (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set ℍ[ℚ, a, b]))
    (N : ℕ) [NeZero N] (hq'N : ¬ q' ∣ N)
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hm : IsMaximalOrder (Submodule.conjByFiniteIdele Λ₁ m))
    (R : Submodule ℤ ℍ[ℚ, a, b]) (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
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
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ] (hℓq' : ℓ ≠ q') (hℓN : ¬ ℓ ∣ N)
    (hα : (heckeAlphaC κ N ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ N ℓ).toRingHom.IsIntegral)
    (hG : HeckeMatch.GeomFibreCount q' κ N ℓ hα hβ) :
    letI := fintypeClassSet hdef.1 hdef.2.1 R (by rw [hR]; exact hΛ₁.isOrder.inf hm.isOrder)
    ((ssHeckeMatrixC q' κ N ℓ hα hβ).submatrix e e).map (Int.cast : ℤ → ℚ) =
      RH.GluedGenus.heckeAt (RH.GluedGenus.brandtGenus R) ℓ := by
  let := fintypeClassSet hdef.1 hdef.2.1 R (by rw [hR]; exact hΛ₁.isOrder.inf hm.isOrder)
  exact RH.GluedGenus.hecke_eq_heckeAt_brandtGenus_of_geom q' X₁ hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ N hq'N m hm₁ hmN hm R hR hRN e he ℓ hℓq' hℓN hα hβ hG

end Gluing

section Shtuka

set_option synthInstance.maxHeartbeats 1600000 in
set_option maxHeartbeats 4000000 in
open Classical in
/-- **The Čerednik–Drinfeld shtuka from the FLT matching, with no finiteness hypothesis.**
`cd_ss_shtuka_ramanujan_of_matching` with the class set of `Λ₁` finite by `finite_classSet_of_isOrder` (`hdef` makes the
algebra definite). -/
theorem cd_ss_shtuka_ramanujan_of_matching_definite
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
  have := fintypeClassSet hdef.1 hdef.2.1 Λ₁ hΛ₁.isOrder
  exact cd_ss_shtuka_ramanujan_of_matching hToric hComm hES hSMul hWeil hRedSmul hRedInj hRedIn hField hFrob hAlgCl hKrC hα hβ hCorr hWcomm hWexch hWpos hPD q' A hA X₁ hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ hMatch data hKr hlegs hw v hRv γ hq hγ

set_option synthInstance.maxHeartbeats 1600000 in
set_option maxHeartbeats 4000000 in
open Classical in
/-- **The Čerednik–Drinfeld shtuka from the FLT matching and Deuring's curve, with no finiteness hypothesis.**
`cd_ss_shtuka_ramanujan_of_deuring` with the class set of `Λ₁` finite by `finite_classSet_of_isOrder`. -/
theorem cd_ss_shtuka_ramanujan_of_deuring_definite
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
  have := fintypeClassSet hdef.1 hdef.2.1 Λ₁ hΛ₁.isOrder
  exact cd_ss_shtuka_ramanujan_of_deuring hToric hComm hES hSMul hWeil hRedSmul hRedInj hRedIn hField hFrob hAlgCl hKrC hα hβ hCorr hWcomm hWexch hWpos hPD q' A hA a b hdef Λ₁ hΛ₁ hMatch hDeur data hKr hlegs hw v hRv γ hq hγ

end Shtuka

end RH.CdData
