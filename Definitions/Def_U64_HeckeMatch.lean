-- GENERATED definitions from intake/raw/plans_2026-11-07/weil_positivity/HeckeMatch.lean@221d40752 (lines 1-724, 726-869; commit 221d40752, plans 2026-11-07/weil positivity: HeckeMatch) :: HeckeMatch.IsogQuot.casesOn, HeckeMatch.IsogQuot, HeckeMatch.IsogQuot.rec, HeckeMatch.IsogQuot.noConfusion, HeckeMatch.IsogQuot.mk, HeckeMatch.IsogQuot.mk.noConfusion, HeckeMatch.IsogQuot.V, HeckeMatch.IsogQuot.φ, HeckeMatch.resVS, HeckeMatch.GeomFibreCount, HeckeMatch.QuatCosetMatch
-- (intake copy intake/raw/plans_2026-11-07/weil_positivity/HeckeMatch.lean; laid out at the pin as module Plans.Nov07.HeckeMatch = config preamble + lines 1-724, 726-869 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_QuaternionAlgebra_ClassSetHecke
import Definitions.Def_Submodule_FiniteAdeleBox
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.Subfield.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Quotient
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Ring.Subsemiring.Defs
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.Logic.Equiv.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Lattice
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Vendor.FLT.Definitions.Def_AlgebraicCurve_DivisorClassGroup
import Vendor.FLT.Definitions.Def_ModularCurve_CharLDegeneracyHecke
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials
import Vendor.FLT.Definitions.Def_ModularCurve_JqCoeff
import Vendor.FLT.Definitions.Def_ModularCurve_ModuliPlace
import Vendor.FLT.Definitions.Def_ModularCurve_SSDegeneracyHecke
import Vendor.FLT.Definitions.Def_ModularCurve_SupersingularNodePlaces
import Vendor.FLT.Definitions.Def_ModularCurve_X0ModL
import Vendor.FLT.Definitions.Def_WeierstrassCurve_KernelIdeal
import Vendor.FLT.Definitions.Def_WeierstrassCurve_RationalEnd

namespace HeckeMatch

section
open scoped Quaternion TensorProduct NumberField Pointwise
open QuaternionAlgebra CerednikDrinfeld ModularCurve AlgebraicCurve

/-- A rational isogeny `φ : E → V` with kernel `D` and a rational dual `φ'` with `φ' ∘ φ = n`, `φ ∘ φ' = n`. -/
structure IsogQuot {κ : Type} [Field κ] [DecidableEq κ] (E : WeierstrassCurve κ)
    (D : AddSubgroup E.toAffine.Point) (n : ℕ) where
  V : WeierstrassCurve κ
  [ell : V.IsElliptic]
  φ : E.toAffine.Point →+ V.toAffine.Point
  mem : φ ∈ WeierstrassCurve.rationalHomSet κ E V
  φ' : V.toAffine.Point →+ E.toAffine.Point
  mem' : φ' ∈ WeierstrassCurve.rationalHomSet κ V E
  ker_eq : φ.ker = D
  comp_left : φ'.comp φ = n • AddMonoidHom.id _
  comp_right : φ.comp φ' = n • AddMonoidHom.id _

end

end HeckeMatch

namespace HeckeMatch

section
open scoped Quaternion TensorProduct NumberField Pointwise
open QuaternionAlgebra CerednikDrinfeld ModularCurve AlgebraicCurve

/-- The valuation subring on the level-`N` function field cut out by the moduli place of `(E, C)`. -/
noncomputable def resVS (κ : Type) [Field κ] [DecidableEq κ] (N : ℕ) [NeZero N] (E : WeierstrassCurve κ)
    (C : AddSubgroup E.toAffine.Point) : ValuationSubring (modularFunctionFieldC κ N) :=
  (moduliPlace κ N E C).toValuationSubring.comap
    (IntermediateField.inclusion (modularFunctionFieldC_le_full κ N)).toRingHom

end

end HeckeMatch

namespace HeckeMatch

section
open scoped Quaternion TensorProduct NumberField Pointwise
open QuaternionAlgebra CerednikDrinfeld ModularCurve AlgebraicCurve

/-- Open geometric input (G): at a supersingular place `x` of level `N` that is the moduli place of `(E, C)`,
the `ℓ`-correspondence column `ssHeckeMatrixC · x` counts the order-`ℓ` subgroups `D` of `E` by the moduli place
of `(E/D, image of C)`. -/
def GeomFibreCount (q' : ℕ) (κ : Type) [Field κ] [DecidableEq κ] (N : ℕ) [NeZero N] (ℓ : ℕ) [NeZero ℓ]
    (hα : (heckeAlphaC κ N ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ N ℓ).toRingHom.IsIntegral) : Prop :=
  ∀ (E : WeierstrassCurve κ) [E.IsElliptic] (C : AddSubgroup E.toAffine.Point), IsAddCyclic C → Nat.card C = N →
    ∀ x : ↥(ssPlaces q' N κ), x.1.toValuationSubring = resVS κ N E C →
    ∀ (Q : (D : {D : AddSubgroup E.toAffine.Point // Nat.card D = ℓ}) → IsogQuot E D.1 ℓ)
      (g : {D : AddSubgroup E.toAffine.Point // Nat.card D = ℓ} → ↥(ssPlaces q' N κ)),
      (∀ D, (g D).1.toValuationSubring = resVS κ N (Q D).V (C.map (Q D).φ)) →
      ∀ y : ↥(ssPlaces q' N κ), ssHeckeMatrixC q' κ N ℓ hα hβ y x = Nat.card {D // g D = y}

end

end HeckeMatch

namespace HeckeMatch

section
open scoped Quaternion TensorProduct NumberField Pointwise
open QuaternionAlgebra CerednikDrinfeld ModularCurve AlgebraicCurve

/-- Open quaternionic input (Q): for a realisation `(W, χ, d, W', ψ)` of the idele `x`, the cosets `hU`,
`h ∈ primeHeckeSet R ℓ`, are in bijection with the order-`ℓ` subgroups `D` of `W`, compatibly with kernel ideals:
the quotient by `D` realises `x * h`, and its level-`N` pushforward realises `x * h * m`. -/
def QuatCosetMatch {κ : Type} [Field κ] [DecidableEq κ] (X₁ : WeierstrassCurve κ) {a b : ℚ}
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* ℍ[ℚ, a, b])
    (N : ℕ) (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (R : Submodule ℤ ℍ[ℚ, a, b]) (ℓ : ℕ) : Prop :=
  ∀ (x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (W : WeierstrassCurve κ) [W.IsElliptic]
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
    ∃ (Φ : {c : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ Submodule.finiteIdeleStabilizer R //
          ∃ h ∈ primeHeckeSet R ℓ, (h : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸
            Submodule.finiteIdeleStabilizer R) = c} ≃
        {D : AddSubgroup W.toAffine.Point // Nat.card D = ℓ})
      (Q : (D : {D : AddSubgroup W.toAffine.Point // Nat.card D = ℓ}) → IsogQuot W D.1 ℓ)
      (Q' : (D : {D : AddSubgroup W.toAffine.Point // Nat.card D = ℓ}) → IsogQuot (Q D).V (ψ.ker.map (Q D).φ) N),
      ∀ (h : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (hh : h ∈ primeHeckeSet R ℓ),
        θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ (Q (Φ ⟨h, h, hh, rfl⟩)).V ((Q (Φ ⟨h, h, hh, rfl⟩)).φ.comp χ) =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ (x * h) : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) ∧
        θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ (Q' (Φ ⟨h, h, hh, rfl⟩)).V
            ((Q' (Φ ⟨h, h, hh, rfl⟩)).φ.comp ((Q (Φ ⟨h, h, hh, rfl⟩)).φ.comp χ)) =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ (x * h * m) : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b])

end

end HeckeMatch
