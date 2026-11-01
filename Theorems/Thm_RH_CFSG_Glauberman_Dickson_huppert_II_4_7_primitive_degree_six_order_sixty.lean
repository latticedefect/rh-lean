-- GENERATED statement from intake/raw/plans_2026-10-31/cfsg/Dickson.lean@505ddc6 (namespaces CFSG.* -> RH.CFSG.*, and RH.Wiring) :: CFSG.Glauberman.Dickson.huppert_II_4_7_primitive_degree_six_order_sixty
-- (intake copy intake/raw/plans_2026-10-31/cfsg/Dickson.lean; laid out at the pin as module Plans.Oct31.Dickson = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_CFSG_Glauberman_Dickson_huppert_II_4_7_primitive_degree_six_order_sixty
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Faithful
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.SetTheory.Cardinal.Finite

namespace RH.CFSG.Glauberman.Dickson

section
open scoped Pointwise
open scoped LinearAlgebra.Projectivization
universe u v

/-- Huppert II.4.7, in the degree-six, order-sixty case used by II.8.25:
a faithful primitive permutation group of degree six and order sixty is `A5`. -/
@[blueprint "thm:rh-cfsg-glauberman-dickson-huppert-ii-4-7-primitive-degree-six-order-sixty"]
theorem huppert_II_4_7_primitive_degree_six_order_sixty
    {G Ω : Type u} [Group G] [Finite G] [MulAction G Ω] [Finite Ω]
    [FaithfulSMul G Ω]
    (hprimitive : MulAction.IsPreprimitive G Ω)
    (hΩcard : Nat.card Ω = 6) (hGcard : Nat.card G = 60) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by p2m_exact_reverting @P2MW.S_RH_CFSG_Glauberman_Dickson_huppert_II_4_7_primitive_degree_six_order_sixty.solution

end

end RH.CFSG.Glauberman.Dickson
