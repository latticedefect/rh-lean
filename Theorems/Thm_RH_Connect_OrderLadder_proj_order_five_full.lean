-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean@3fa75e06 (whole file; commit 3fa75e06, order ladder, A5 clause of galoisImage_cases) :: RH.Connect.OrderLadder.proj_order_five_full
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean; laid out at the pin as module Plans.Nov01.OrderLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_OrderLadder_proj_order_five_full
import Definitions.Def_RH_Lattice_OrderLadder
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Nontrivial.Defs

namespace RH.Connect.OrderLadder

section
open Matrix
open scoped Quaternion
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
variable [Nontrivial A] {x : A} {t d : K}

/-- If a non-scalar x with $x^2=tx-d$ has $x^5=c$ scalar, then $t^4-3dt^2+d^2=0$ and $c+d(t^3-2dt)=0$. -/
@[blueprint "thm:rh-connect-orderladder-proj-order-five-full"]
theorem proj_order_five_full (h : x * x = t • x - d • (1 : A)) (hx : NonScalar (K := K) x) {c : K}
    (hc : x ^ 5 = c • (1 : A)) :
    t ^ 4 - 3 * d * t ^ 2 + d ^ 2 = 0 ∧ c + d * (t ^ 3 - 2 * d * t) = 0 := by p2m_exact_reverting @P2MW.S_RH_Connect_OrderLadder_proj_order_five_full.solution

end

end RH.Connect.OrderLadder
