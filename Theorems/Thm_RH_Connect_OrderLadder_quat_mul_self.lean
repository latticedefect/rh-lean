-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean@3fa75e06 (whole file; commit 3fa75e06, order ladder, A5 clause of galoisImage_cases) :: RH.Connect.OrderLadder.quat_mul_self
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean; laid out at the pin as module Plans.Nov01.OrderLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_OrderLadder_quat_mul_self
import Definitions.Def_RH_Lattice_OrderLadder
import Mathlib.Algebra.Field.Defs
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

/-- In a quaternion algebra, $x^2=\operatorname{trd}(x)x-\operatorname{nrd}(x)$. -/
@[blueprint "thm:rh-connect-orderladder-quat-mul-self"]
theorem quat_mul_self (x : ℍ[K, a, b]) :
    x * x = qtrd a b x • x - qnrd a b x • (1 : ℍ[K, a, b]) := by p2m_exact_reverting @P2MW.S_RH_Connect_OrderLadder_quat_mul_self.solution

end

end RH.Connect.OrderLadder
