-- GENERATED statement from intake/raw/plans_2026-10-31/cfsg/GaloisDickson.lean@95ba21d (namespace RH.Wiring and the Anthropic FLT closure; lines 46-82, 16391-20003, 20034-20172: its copy of Dickson.lean left out) :: RH.Wiring.torsionGaloisRep_mulVec
-- (intake copy intake/raw/plans_2026-10-31/cfsg/GaloisDickson.lean; laid out at the pin as module Plans.Oct31.GaloisDickson = config preamble + lines 46-82, 16391-20003, 20034-20172 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Wiring_torsionGaloisRep_mulVec
import Definitions.Def_FLTPrelim_GaloisRep
import Definitions.Def_RH_Wiring_GaloisRep
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

namespace RH.Wiring

section
universe r s v
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open scoped WeierstrassCurve.Affine
variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K]
variable (W : WeierstrassCurve F) (ℓ : ℕ)

/-- Coordinates: `ρ σ` acts on coordinate vectors of `E[ℓ]` as `σ` acts on points. -/
@[blueprint "thm:rh-wiring-torsiongaloisrep-mulvec"]
theorem torsionGaloisRep_mulVec (b : Module.Basis (Fin 2) (ZMod ℓ) (EllTors W K ℓ)) (σ : K ≃ₐ[F] K)
    (x : EllTors W K ℓ) :
    ((torsionGaloisRep W ℓ b σ : GL (Fin 2) (ZMod ℓ)) : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).mulVec (b.repr x) =
      b.repr (σ • x) := by p2m_exact_reverting @P2MW.S_RH_Wiring_torsionGaloisRep_mulVec.solution

end

end RH.Wiring
