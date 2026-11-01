-- GENERATED statement from intake/raw/plans_2026-10-31/cfsg/A5.lean@4cc612c (namespace RH.CFSG.A5; lines 1-11, 42-47, 457-501, 688-703, 708: the copies of Dickson.lean declarations left out) :: RH.CFSG.A5.nonempty_psl2_five_equiv_alt
-- (intake copy intake/raw/plans_2026-10-31/cfsg/A5.lean; laid out at the pin as module Plans.Oct31.A5 = config preamble + lines 1-11, 42-47, 457-501, 688-703, 708-708 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_CFSG_A5_nonempty_psl2_five_equiv_alt
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Logic.Equiv.Defs

namespace RH.CFSG.A5

section
universe u
open Matrix

@[blueprint "thm:rh-cfsg-a5-nonempty-psl2-five-equiv-alt"]
theorem nonempty_psl2_five_equiv_alt :
    Nonempty (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5) ≃*
      alternatingGroup (Fin 5)) := by p2m_exact_reverting @P2MW.S_RH_CFSG_A5_nonempty_psl2_five_equiv_alt.solution

end

end RH.CFSG.A5
