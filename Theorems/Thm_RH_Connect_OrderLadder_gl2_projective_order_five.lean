-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean@3fa75e06 (whole file; commit 3fa75e06, order ladder, A5 clause of galoisImage_cases) :: RH.Connect.OrderLadder.gl2_projective_order_five
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean; laid out at the pin as module Plans.Nov01.OrderLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_OrderLadder_gl2_projective_order_five
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

namespace RH.Connect.OrderLadder

section
open Matrix
open scoped Quaternion
variable {K : Type*} [Field K]

/-- If a non-scalar 2 by 2 matrix has scalar fifth power, then $\operatorname{tr}^4-3\det\operatorname{tr}^2+\det^2=0$. -/
@[blueprint "thm:rh-connect-orderladder-gl2-projective-order-five"]
theorem gl2_projective_order_five (M : Matrix (Fin 2) (Fin 2) K) (hns : M 0 1 ≠ 0 ∨ M 1 0 ≠ 0 ∨ M 0 0 ≠ M 1 1)
    {c : K} (h5 : M ^ 5 = c • (1 : Matrix (Fin 2) (Fin 2) K)) :
    M.trace ^ 4 - 3 * M.det * M.trace ^ 2 + M.det ^ 2 = 0 := by p2m_exact_reverting @P2MW.S_RH_Connect_OrderLadder_gl2_projective_order_five.solution

end

end RH.Connect.OrderLadder
