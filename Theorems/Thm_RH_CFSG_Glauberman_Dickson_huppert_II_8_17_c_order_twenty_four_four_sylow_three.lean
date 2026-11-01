-- GENERATED statement from intake/raw/plans_2026-10-31/cfsg/Dickson.lean@505ddc6 (namespaces CFSG.* -> RH.CFSG.*, and RH.Wiring) :: CFSG.Glauberman.Dickson.huppert_II_8_17_c_order_twenty_four_four_sylow_three
-- (intake copy intake/raw/plans_2026-10-31/cfsg/Dickson.lean; laid out at the pin as module Plans.Oct31.Dickson = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_CFSG_Glauberman_Dickson_huppert_II_8_17_c_order_twenty_four_four_sylow_three
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Finite.Defs
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Sylow
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.Notation
import Mathlib.SetTheory.Cardinal.Finite

namespace RH.CFSG.Glauberman.Dickson

section
universe u

/-- Huppert II.8.17(c): a group of order twenty-four with four Sylow
`3`-subgroups and trivial center is `S₄`. -/
@[blueprint "thm:rh-cfsg-glauberman-dickson-huppert-ii-8-17-c-order-twenty-four-four-sylow-three"]
theorem huppert_II_8_17_c_order_twenty_four_four_sylow_three
    {G : Type u} [Group G] [Finite G]
    (hGcard : Nat.card G = 24) (hSylow : Nat.card (Sylow 3 G) = 4)
    (hcenter : Subgroup.center G = ⊥) :
    Nonempty (G ≃* Equiv.Perm (Fin 4)) := by p2m_exact_reverting @P2MW.S_RH_CFSG_Glauberman_Dickson_huppert_II_8_17_c_order_twenty_four_four_sylow_three.solution

end

end RH.CFSG.Glauberman.Dickson
