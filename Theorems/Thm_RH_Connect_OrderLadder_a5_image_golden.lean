-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean@3fa75e06 (whole file; commit 3fa75e06, order ladder, A5 clause of galoisImage_cases) :: RH.Connect.OrderLadder.a5_image_golden
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean; laid out at the pin as module Plans.Nov01.OrderLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_OrderLadder_a5_image_golden
import Definitions.Def_RH_Wiring
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs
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

namespace RH.Connect.OrderLadder

section
open Matrix
open scoped Quaternion
open RH.Wiring

/-- If a mod-ℓ representation has special projective image isomorphic to A5, some element has determinant 1 and trace satisfying $t^4-3t^2+1=0$. -/
@[blueprint "thm:rh-connect-orderladder-a5-image-golden"]
theorem a5_image_golden {G : Type*} [Group G] (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (ρ : G →* GL (Fin 2) (ZMod ℓ))
    (h : Nonempty (specialProjImage ρ ≃* alternatingGroup (Fin 5))) :
    ∃ σ : G, (ρ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).det = 1 ∧
      (ρ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).trace ^ 4 - 3 * (ρ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).trace ^ 2 + 1 = 0 := by p2m_exact_reverting @P2MW.S_RH_Connect_OrderLadder_a5_image_golden.solution

end

end RH.Connect.OrderLadder
