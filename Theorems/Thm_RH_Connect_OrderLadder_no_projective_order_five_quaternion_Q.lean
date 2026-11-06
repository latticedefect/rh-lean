-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean@3fa75e06 (whole file; commit 3fa75e06, order ladder, A5 clause of galoisImage_cases) :: RH.Connect.OrderLadder.no_projective_order_five_quaternion_Q
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean; laid out at the pin as module Plans.Nov01.OrderLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_OrderLadder_no_projective_order_five_quaternion_Q
import Definitions.Def_RH_Lattice_OrderLadder
import Definitions.Def_QuaternionAlgebra_ReducedNorm
import Mathlib.Algebra.Algebra.Defs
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

/-- No quaternion algebra over Q has a non-scalar element of nonzero norm whose fifth power is scalar. -/
@[blueprint "thm:rh-connect-orderladder-no-projective-order-five-quaternion-q"]
theorem no_projective_order_five_quaternion_Q (a b : ℚ) (x : ℍ[ℚ, a, b]) (hd : QuaternionAlgebra.nrd x ≠ 0)
    (hns : NonScalar (K := ℚ) x) {c : ℚ} (h5 : x ^ 5 = c • (1 : ℍ[ℚ, a, b])) : False := by p2m_exact_reverting @P2MW.S_RH_Connect_OrderLadder_no_projective_order_five_quaternion_Q.solution

end

end RH.Connect.OrderLadder
