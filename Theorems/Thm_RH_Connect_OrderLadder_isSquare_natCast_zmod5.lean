-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean@3fa75e06 (whole file; commit 3fa75e06, order ladder, A5 clause of galoisImage_cases) :: RH.Connect.OrderLadder.isSquare_natCast_zmod5
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean; laid out at the pin as module Plans.Nov01.OrderLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_OrderLadder_isSquare_natCast_zmod5
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.OrderLadder

section
open Matrix
open scoped Quaternion

/-- For `0 < m < 5`, `m` is a square in `ZMod 5` iff `m = 1` or `m = 4`. -/
@[blueprint "thm:rh-connect-orderladder-issquare-natcast-zmod5"]
theorem isSquare_natCast_zmod5 : ∀ m < 5, m ≠ 0 → (IsSquare ((m : ℕ) : ZMod 5) ↔ (m = 1 ∨ m = 4)) := by p2m_exact_reverting @P2MW.S_RH_Connect_OrderLadder_isSquare_natCast_zmod5.solution

end

end RH.Connect.OrderLadder
