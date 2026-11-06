-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean@3fa75e06 (whole file; commit 3fa75e06, order ladder, A5 clause of galoisImage_cases) :: RH.Connect.OrderLadder.quat_golden_of_order_five
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean; laid out at the pin as module Plans.Nov01.OrderLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_OrderLadder_quat_golden_of_order_five
import Definitions.Def_RH_Lattice_OrderLadder
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.OrderLadder

section
open Matrix
open scoped Quaternion
variable {K : Type*} [Field K] (a b : K)

/-- A norm-one quaternion of order 5 has golden reduced trace. -/
@[blueprint "thm:rh-connect-orderladder-quat-golden-of-order-five"]
theorem quat_golden_of_order_five (x : ℍ[K, a, b]) (hn : qnrd a b x = 1) (h5 : x ^ 5 = 1) (h1 : x ≠ 1) :
    qtrd a b x ^ 2 + qtrd a b x - 1 = 0 := by p2m_exact_reverting @P2MW.S_RH_Connect_OrderLadder_quat_golden_of_order_five.solution

end

end RH.Connect.OrderLadder
