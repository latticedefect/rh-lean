-- GENERATED definitions from intake/raw/plans_2026-10-31/cfsg/GaloisDickson.lean@95ba21d (namespace RH.Wiring and the Anthropic FLT closure; lines 46-82, 16391-20003, 20034-20172: its copy of Dickson.lean left out) :: RH.Wiring.EllTors, RH.Wiring.galoisLin, RH.Wiring.galoisLin_apply, RH.Wiring.galoisEnd, RH.Wiring.torsionGaloisRep
-- (intake copy intake/raw/plans_2026-10-31/cfsg/GaloisDickson.lean; laid out at the pin as module Plans.Oct31.GaloisDickson = config preamble + lines 46-82, 16391-20003, 20034-20172 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_FLTPrelim_GaloisRep
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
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

namespace RH.Wiring

section
universe r s v
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open scoped WeierstrassCurve.Affine
variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K]

/-- The `ℓ`-torsion `E[ℓ](K)` of `W` over `K`, with FLT's `𝔽_ℓ`-module structure. -/
abbrev EllTors (W : WeierstrassCurve F) (K : Type*) [Field K] [DecidableEq K] [Algebra F K] (ℓ : ℕ) :=
  Submodule.torsionBy ℤ (W⁄K).Point ℓ

end

end RH.Wiring

namespace RH.Wiring

section
universe r s v
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open scoped WeierstrassCurve.Affine
variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K]
variable (W : WeierstrassCurve F) (ℓ : ℕ)

/-- `σ ∈ Aut(K/F)` acts on `E[ℓ]` `𝔽_ℓ`-linearly (it is additive, and `𝔽_ℓ`-linearity of an additive map is automatic). -/
noncomputable def galoisLin (σ : K ≃ₐ[F] K) : EllTors W K ℓ →ₗ[ZMod ℓ] EllTors W K ℓ :=
  AddMonoidHom.toZModLinearMap ℓ (DistribSMul.toAddMonoidHom (EllTors W K ℓ) σ)

end

end RH.Wiring

namespace RH.Wiring

section
universe r s v
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open scoped WeierstrassCurve.Affine
variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K]
variable (W : WeierstrassCurve F) (ℓ : ℕ)

@[simp] theorem galoisLin_apply (σ : K ≃ₐ[F] K) (x : EllTors W K ℓ) : galoisLin W ℓ σ x = σ • x := rfl

end

end RH.Wiring

namespace RH.Wiring

section
universe r s v
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open scoped WeierstrassCurve.Affine
variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K]
variable (W : WeierstrassCurve F) (ℓ : ℕ)

/-- The Galois action on `E[ℓ]` as a monoid hom into `𝔽_ℓ`-linear endomorphisms. -/
noncomputable def galoisEnd : (K ≃ₐ[F] K) →* Module.End (ZMod ℓ) (EllTors W K ℓ) where
  toFun := galoisLin W ℓ
  map_one' := by ext x; simp
  map_mul' σ τ := by ext x; simp [mul_smul]

end

end RH.Wiring

namespace RH.Wiring

section
universe r s v
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open scoped WeierstrassCurve.Affine
variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K]
variable (W : WeierstrassCurve F) (ℓ : ℕ)

/-- **The mod-`ℓ` Galois representation of `W` in a chosen `𝔽_ℓ`-basis `b` of `E[ℓ]`.** -/
noncomputable def torsionGaloisRep (b : Module.Basis (Fin 2) (ZMod ℓ) (EllTors W K ℓ)) :
    (K ≃ₐ[F] K) →* GL (Fin 2) (ZMod ℓ) :=
  ((LinearMap.toMatrixAlgEquiv b : Module.End (ZMod ℓ) (EllTors W K ℓ) ≃ₐ[ZMod ℓ] Matrix (Fin 2) (Fin 2) (ZMod ℓ)) :
      Module.End (ZMod ℓ) (EllTors W K ℓ) →* Matrix (Fin 2) (Fin 2) (ZMod ℓ)).comp (galoisEnd W ℓ) |>.toHomUnits

end

end RH.Wiring
