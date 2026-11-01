-- GENERATED statement from intake/raw/plans_2026-10-31/cfsg/S3.lean@4cc612c (namespace RH.CFSG.S3) :: RH.CFSG.S3.nonempty_gl2_mulEquiv_perm3
-- (intake copy intake/raw/plans_2026-10-31/cfsg/S3.lean; laid out at the pin as module Plans.Oct31.S3 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_CFSG_S3_nonempty_gl2_mulEquiv_perm3
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Logic.Equiv.Defs

namespace RH.CFSG.S3

section
open Subgroup Matrix

@[blueprint "thm:rh-cfsg-s3-nonempty-gl2-mulequiv-perm3"]
theorem nonempty_gl2_mulEquiv_perm3 : Nonempty (GL (Fin 2) (ZMod 2) ≃* Equiv.Perm (Fin 3)) := by p2m_exact_reverting @P2MW.S_RH_CFSG_S3_nonempty_gl2_mulEquiv_perm3.solution

end

end RH.CFSG.S3
