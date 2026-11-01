-- GENERATED statement from intake/raw/plans_2026-10-31/cfsg/Dickson.lean@505ddc6 (namespaces CFSG.* -> RH.CFSG.*, and RH.Wiring) :: CFSG.Quasithin.Dickson.overgroup_alternating_five_psl2_prime
-- (intake copy intake/raw/plans_2026-10-31/cfsg/Dickson.lean; laid out at the pin as module Plans.Oct31.Dickson = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_CFSG_Quasithin_Dickson_overgroup_alternating_five_psl2_prime
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Logic.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Notation
import Mathlib.SetTheory.Cardinal.Finite

namespace RH.CFSG.Quasithin.Dickson

section
open scoped commutatorElement

@[blueprint "thm:rh-cfsg-quasithin-dickson-overgroup-alternating-five-psl2-prime"]
theorem overgroup_alternating_five_psl2_prime
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {M L : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p))} (hML : M ≤ L)
    (hM : Nonempty (M ≃* alternatingGroup (Fin 5))) : L = ⊤ ∨ Nat.card L = 60 := by p2m_exact_reverting @P2MW.S_RH_CFSG_Quasithin_Dickson_overgroup_alternating_five_psl2_prime.solution

end

end RH.CFSG.Quasithin.Dickson
