-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean@3fa75e06 (whole file; commit 3fa75e06, order ladder, A5 clause of galoisImage_cases) :: RH.Connect.OrderLadder.golden_root_of_quartic
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean; laid out at the pin as module Plans.Nov01.OrderLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_OrderLadder_golden_root_of_quartic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.OrderLadder

section
open Matrix
open scoped Quaternion

/-- A root of $t^4-3t^2+1$ in a field yields a root of $u^2+u-1$. -/
@[blueprint "thm:rh-connect-orderladder-golden-root-of-quartic"]
theorem golden_root_of_quartic {K : Type*} [Field K] (t : K) (h : t ^ 4 - 3 * t ^ 2 + 1 = 0) :
    ∃ u : K, u ^ 2 + u - 1 = 0 := by p2m_exact_reverting @P2MW.S_RH_Connect_OrderLadder_golden_root_of_quartic.solution

end

end RH.Connect.OrderLadder
