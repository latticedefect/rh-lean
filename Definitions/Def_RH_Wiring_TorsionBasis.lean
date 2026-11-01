-- GENERATED definitions from intake/raw/plans_2026-10-31/cfsg/GaloisDickson.lean@95ba21d (namespace RH.Wiring and the Anthropic FLT closure; lines 46-82, 16391-20003, 20034-20172: its copy of Dickson.lean left out) :: RH.Wiring.torsionBasis, RH.Wiring.galoisRep, RH.Wiring.galoisRepQ
-- (intake copy intake/raw/plans_2026-10-31/cfsg/GaloisDickson.lean; laid out at the pin as module Plans.Oct31.GaloisDickson = config preamble + lines 46-82, 16391-20003, 20034-20172 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_FLTPrelim_GaloisRep
import Definitions.Def_RH_Wiring_GaloisRep
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Logic.Basic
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
import Theorems.Thm_RH_Wiring_finrank_torsion_eq_two

namespace RH.Wiring

section
universe r s v
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open scoped WeierstrassCurve.Affine
variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K] [IsAlgClosed K]
  (W : WeierstrassCurve F) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime]

/-- A chosen `𝔽_ℓ`-basis of `E[ℓ]`. -/
noncomputable def torsionBasis (hℓ : (ℓ : K) ≠ 0) : Module.Basis (Fin 2) (ZMod ℓ) (EllTors W K ℓ) :=
  haveI : Module.Finite (ZMod ℓ) (EllTors W K ℓ) :=
    Module.finite_of_finrank_pos (by rw [finrank_torsion_eq_two W ℓ hℓ]; norm_num)
  Module.finBasisOfFinrankEq (ZMod ℓ) (EllTors W K ℓ) (finrank_torsion_eq_two W ℓ hℓ)

end

end RH.Wiring

namespace RH.Wiring

section
universe r s v
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open scoped WeierstrassCurve.Affine
variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K] [IsAlgClosed K]
  (W : WeierstrassCurve F) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime]

/-- **The mod-`ℓ` Galois representation** `Aut(K/F) →* GL₂(𝔽_ℓ)` of an elliptic curve `W` over `F`, `K ⊇ F`
algebraically closed with `ℓ ≠ 0` in `K`. -/
noncomputable def galoisRep (hℓ : (ℓ : K) ≠ 0) : (K ≃ₐ[F] K) →* GL (Fin 2) (ZMod ℓ) :=
  torsionGaloisRep W ℓ (torsionBasis W ℓ hℓ)

end

end RH.Wiring

namespace RH.Wiring

section
universe r s v
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open scoped WeierstrassCurve.Affine

/-- The mod-`ℓ` Galois representation `Gal(ℚ̄/ℚ) →* GL₂(𝔽_ℓ)` of an elliptic curve over `ℚ` (basis chosen). -/
noncomputable def galoisRepQ (E : WeierstrassCurve ℚ) [E.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime] :
    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (ZMod ℓ) :=
  galoisRep (K := AlgebraicClosure ℚ) E ℓ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)

end

end RH.Wiring
