-- VENDORED from intake/raw/plans_2026-12-12/glued_genus/HeckeJoin.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: HeckeJoin): the module laid out at Gate A as Plans.Dec12.HeckeJoin, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit64. Do not edit; regenerate.
import Vendor.Nov07.HeckeMatch
import Vendor.Dec12.BrandtGenus
import Vendor.Dec12.HeckeCosets
import Definitions.Def_U64_BrandtGenus
import Definitions.Def_U64_HeckeMatch

/-!
# The Brandt matrix at every prime `ℓ ≠ q'` on the quaternion genus

The record reduced the match of the Brandt matrix at `ℓ ≠ q'` with the supersingular Hecke correspondence
`ssHeckeMatrixC` to two inputs (`HeckeMatch.ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_cosets_of_geom`,
`plans_2026-11-07/weil_positivity/HeckeMatch.lean`, standard axioms): (L4) `ℓ + 1` elements of the `ℓ`-Hecke set in distinct
cosets, and (G) `HeckeMatch.GeomFibreCount`, the supersingular correspondence's column at `(E, C)` counting the order-`ℓ`
subgroups of `E`. Here it is read on `brandtGenus R`: with (L4) and (G), the gluing operator at `ℓ` is the supersingular
Hecke correspondence (`hecke_eq_heckeAt_brandtGenus`); with (L4) proved (`HeckeCosets.lean`) the one input left is (G)
(`hecke_eq_heckeAt_brandtGenus_of_geom`). With `ShtukaJoin.frob_eq_heckeAt_brandtGenus` at `q'`, every
gluing operator of the quaternion genus at a prime not dividing `N` is a correspondence on the supersingular places.
The attribute lines are HeckeMatch's own, so the statement elaborates with the same instances.
-/


set_option autoImplicit false
open scoped Quaternion TensorProduct NumberField Pointwise
open QuaternionAlgebra CerednikDrinfeld ModularCurve AlgebraicCurve

/-- **The supersingular Hecke correspondence is the gluing at `ℓ`.** Under the Čerednik–Drinfeld hypotheses, for a prime
`ℓ ≠ q'` not dividing `N`, given (L4) (`hL4`: `ℓ + 1` elements of `primeHeckeSet R ℓ` in distinct cosets of `R̂^×`) and (G)
(`hG`: `HeckeMatch.GeomFibreCount`), and with the class set finite, the matrix `ssHeckeMatrixC` of the `ℓ`-correspondence on
the supersingular places, re-indexed by `e` and read in `ℚ`, is `heckeAt (brandtGenus R) ℓ`. On the proof path it carries
the record's shtuka from `q'` to every prime `ℓ ∤ q'N` of the quaternion genus; its open inputs are (L4) and (G). -/
theorem RH.GluedGenus.hecke_eq_heckeAt_brandtGenus_vendored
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
    (hG : HeckeMatch.GeomFibreCount q' κ N ℓ hα hβ)
    [Fintype (ClassSet (Submodule.finiteIdeleStabilizer R))] :
    ((ssHeckeMatrixC q' κ N ℓ hα hβ).submatrix e e).map (Int.cast : ℤ → ℚ) =
      RH.GluedGenus.heckeAt (RH.GluedGenus.brandtGenus R) ℓ := by
  ext i j
  rw [Matrix.map_apply, Matrix.submatrix_apply, RH.GluedGenus.heckeAt_brandtGenus_vendored,
    HeckeMatch.ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_cosets_of_geom_vendored
      q' X₁ hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ N hq'N m hm₁ hmN hm R hR hRN e he ℓ hℓq' hℓN hα hβ hL4 hG i j]


/-- **The supersingular Hecke correspondence is the gluing at `ℓ`, with (L4) proved.** As
`hecke_eq_heckeAt_brandtGenus`, with the `ℓ + 1` Hecke cosets supplied by `exists_primeHeckeSet_injective_cosets`: under
the Čerednik–Drinfeld hypotheses, for a prime `ℓ ≠ q'` not dividing `N` and given (G) (`hG`), the matrix `ssHeckeMatrixC`
of the `ℓ`-correspondence on the supersingular places, re-indexed by `e` and read in `ℚ`, is
`heckeAt (brandtGenus R) ℓ`. On the proof path it carries the record's shtuka to every prime `ℓ ∤ q'N` of the quaternion
genus; its one open input is (G). -/
theorem RH.GluedGenus.hecke_eq_heckeAt_brandtGenus_of_geom_vendored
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
    (hG : HeckeMatch.GeomFibreCount q' κ N ℓ hα hβ)
    [Fintype (ClassSet (Submodule.finiteIdeleStabilizer R))] :
    ((ssHeckeMatrixC q' κ N ℓ hα hβ).submatrix e e).map (Int.cast : ℤ → ℚ) =
      RH.GluedGenus.heckeAt (RH.GluedGenus.brandtGenus R) ℓ :=
  RH.GluedGenus.hecke_eq_heckeAt_brandtGenus_vendored q' X₁ hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ N hq'N m hm₁ hmN hm R hR hRN e he
    ℓ hℓq' hℓN hα hβ
    (RH.GluedGenus.exists_primeHeckeSet_injective_cosets_vendored q' hdef Λ₁ hΛ₁ N m hm₁ hmN R hR ℓ Fact.out hℓq' hℓN) hG

#print axioms RH.GluedGenus.hecke_eq_heckeAt_brandtGenus_vendored
#print axioms RH.GluedGenus.hecke_eq_heckeAt_brandtGenus_of_geom_vendored
