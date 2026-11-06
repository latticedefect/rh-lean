-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean@3fa75e06 (whole file; commit 3fa75e06, order ladder, A5 clause of galoisImage_cases) :: RH.Connect.OrderLadder.cm_orders_at_167
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean; laid out at the pin as module Plans.Nov01.OrderLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_OrderLadder_cm_orders_at_167
import Definitions.Def_QuaternionAlgebra_ReducedNorm
import Definitions.Def_RH_Thesis_Ricci_CMOrders
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Rat
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.OrderLadder

section
open Matrix
open scoped Quaternion
open RH.Thesis.Ricci.CMOrders

/-- The elements `jA 55` and `jB 41` both have reduced norm 167. -/
@[blueprint "thm:rh-connect-orderladder-cm-orders-at-167"]
theorem cm_orders_at_167 :
    QuaternionAlgebra.nrd (jA 55) = 167 ∧ QuaternionAlgebra.nrd (jB 41) = 167 := by p2m_exact_reverting @P2MW.S_RH_Connect_OrderLadder_cm_orders_at_167.solution

end

end RH.Connect.OrderLadder
