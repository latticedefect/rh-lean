-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean@3fa75e06 (whole file; commit 3fa75e06, order ladder, A5 clause of galoisImage_cases) :: RH.Connect.OrderLadder.matrix_nonScalar_of_offdiag
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean; laid out at the pin as module Plans.Nov01.OrderLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_OrderLadder_matrix_nonScalar_of_offdiag
import Definitions.Def_RH_Lattice_OrderLadder
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.OrderLadder

section
open Matrix
open scoped Quaternion
variable {K : Type*} [Field K]

/-- If a 2 by 2 matrix has a nonzero off-diagonal entry or unequal diagonal entries, it is not a scalar multiple of the identity. -/
@[blueprint "thm:rh-connect-orderladder-matrix-nonscalar-of-offdiag"]
theorem matrix_nonScalar_of_offdiag {M : Matrix (Fin 2) (Fin 2) K} (h : M 0 1 ≠ 0 ∨ M 1 0 ≠ 0 ∨ M 0 0 ≠ M 1 1) :
    NonScalar (K := K) M := by p2m_exact_reverting @P2MW.S_RH_Connect_OrderLadder_matrix_nonScalar_of_offdiag.solution

end

end RH.Connect.OrderLadder
