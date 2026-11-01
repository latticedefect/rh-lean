-- GENERATED statement from intake/raw/plans_2026-10-31/cfsg/S3.lean@4cc612c (namespace RH.CFSG.S3) :: RH.CFSG.S3.nonempty_mulEquiv_perm_three_of_card_six
-- (intake copy intake/raw/plans_2026-10-31/cfsg/S3.lean; laid out at the pin as module Plans.Oct31.S3 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_CFSG_S3_nonempty_mulEquiv_perm_three_of_card_six
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Finite.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs
import Mathlib.SetTheory.Cardinal.Finite

namespace RH.CFSG.S3

section
open Subgroup Matrix

@[blueprint "thm:rh-cfsg-s3-nonempty-mulequiv-perm-three-of-card-six"]
theorem nonempty_mulEquiv_perm_three_of_card_six {K : Type*} [Group K] [Finite K]
    (hK : Nat.card K = 6) (a b : K) (hab : a * b ≠ b * a) :
    Nonempty (K ≃* Equiv.Perm (Fin 3)) := by p2m_exact_reverting @P2MW.S_RH_CFSG_S3_nonempty_mulEquiv_perm_three_of_card_six.solution

end

end RH.CFSG.S3
