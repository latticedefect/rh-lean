-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean@3fa75e06 (whole file; commit 3fa75e06, order ladder, A5 clause of galoisImage_cases) :: RH.Connect.OrderLadder.exists_order_five_alt
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean; laid out at the pin as module Plans.Nov01.OrderLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_OrderLadder_exists_order_five_alt
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs

namespace RH.Connect.OrderLadder

section
open Matrix
open scoped Quaternion

/-- There is an element of order 5 in `alternatingGroup (Fin 5)`. -/
@[blueprint "thm:rh-connect-orderladder-exists-order-five-alt"]
theorem exists_order_five_alt : ∃ x : alternatingGroup (Fin 5), orderOf x = 5 := by p2m_exact_reverting @P2MW.S_RH_Connect_OrderLadder_exists_order_five_alt.solution

end

end RH.Connect.OrderLadder
