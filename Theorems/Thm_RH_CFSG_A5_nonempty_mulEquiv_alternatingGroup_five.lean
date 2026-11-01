-- GENERATED statement from intake/raw/plans_2026-10-31/cfsg/A5.lean@4cc612c (namespace RH.CFSG.A5; lines 1-11, 42-47, 457-501, 688-703, 708: the copies of Dickson.lean declarations left out) :: RH.CFSG.A5.nonempty_mulEquiv_alternatingGroup_five
-- (intake copy intake/raw/plans_2026-10-31/cfsg/A5.lean; laid out at the pin as module Plans.Oct31.A5 = config preamble + lines 1-11, 42-47, 457-501, 688-703, 708-708 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_CFSG_A5_nonempty_mulEquiv_alternatingGroup_five
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs
import Mathlib.SetTheory.Cardinal.Finite

namespace RH.CFSG.A5

section
universe u
open Matrix

@[blueprint "thm:rh-cfsg-a5-nonempty-mulequiv-alternatinggroup-five"]
theorem nonempty_mulEquiv_alternatingGroup_five {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hG : Nat.card G = 60) : Nonempty (G ≃* alternatingGroup (Fin 5)) := by p2m_exact_reverting @P2MW.S_RH_CFSG_A5_nonempty_mulEquiv_alternatingGroup_five.solution

end

end RH.CFSG.A5
