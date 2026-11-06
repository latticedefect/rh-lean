-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean@3fa75e06 (whole file; commit 3fa75e06, order ladder, A5 clause of galoisImage_cases) :: RH.Connect.OrderLadder.E197_galois_cases
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean; laid out at the pin as module Plans.Nov01.OrderLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_OrderLadder_E197_galois_cases
import Definitions.Def_RH_Lattice_OrderLadder
import Definitions.Def_RH_Wiring
import Definitions.Def_RH_Wiring_TorsionBasis
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.Notation

namespace RH.Connect.OrderLadder

section
open Matrix
open scoped Quaternion
open WeierstrassCurve

/-- For a prime `ℓ ≠ 2`, the special projective image of `galoisRepQ E197 ℓ` is solvable, or the whole target, or isomorphic to `alternatingGroup (Fin 5)` with a golden root in `ZMod ℓ` and an element of determinant 1 whose trace satisfies `t ^ 4 - 3 * t ^ 2 + 1 = 0`. -/
@[blueprint "thm:rh-connect-orderladder-e197-galois-cases"]
theorem E197_galois_cases (ℓ : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) :
    Group.IsSolvable (RH.Wiring.specialProjImage (RH.Wiring.galoisRepQ E197 ℓ)) ∨
      RH.Wiring.specialProjImage (RH.Wiring.galoisRepQ E197 ℓ) = ⊤ ∨
      (Nonempty (RH.Wiring.specialProjImage (RH.Wiring.galoisRepQ E197 ℓ) ≃* alternatingGroup (Fin 5)) ∧
        (∃ t : ZMod ℓ, t ^ 2 + t - 1 = 0) ∧
        ∃ σ, (RH.Wiring.galoisRepQ E197 ℓ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).det = 1 ∧
          (RH.Wiring.galoisRepQ E197 ℓ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).trace ^ 4 -
            3 * (RH.Wiring.galoisRepQ E197 ℓ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).trace ^ 2 + 1 = 0) := by p2m_exact_reverting @P2MW.S_RH_Connect_OrderLadder_E197_galois_cases.solution

end

end RH.Connect.OrderLadder
