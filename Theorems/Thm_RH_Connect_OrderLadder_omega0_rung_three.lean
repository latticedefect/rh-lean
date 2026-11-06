-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean@3fa75e06 (whole file; commit 3fa75e06, order ladder, A5 clause of galoisImage_cases) :: RH.Connect.OrderLadder.omega0_rung_three
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean; laid out at the pin as module Plans.Nov01.OrderLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_OrderLadder_omega0_rung_three
import Definitions.Def_QuaternionAlgebra_ReducedNorm
import Definitions.Def_RH_Thesis_Ricci_CMOrders
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.OrderLadder

section
open Matrix
open scoped Quaternion
open RH.Thesis.Ricci.CMOrders

/-- For every integer m, the element ω of the j = 0 order has order 3, differs from 1, and has reduced trace -1. -/
@[blueprint "thm:rh-connect-orderladder-omega0-rung-three"]
theorem omega0_rung_three (m : ℤ) : omega0 m ^ 3 = 1 ∧ omega0 m ≠ 1 ∧ QuaternionAlgebra.trd (omega0 m) = -1 := by p2m_exact_reverting @P2MW.S_RH_Connect_OrderLadder_omega0_rung_three.solution

end

end RH.Connect.OrderLadder
