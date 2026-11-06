-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean@3fa75e06 (whole file; commit 3fa75e06, order ladder, A5 clause of galoisImage_cases) :: RH.Connect.OrderLadder.golden_root_iff_isSquare_five
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean; laid out at the pin as module Plans.Nov01.OrderLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_OrderLadder_golden_root_iff_isSquare_five
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Basic

namespace RH.Connect.OrderLadder

section
open Matrix
open scoped Quaternion

/-- For a prime `p ≠ 2`, `X² + X − 1` has a root in `ZMod p` iff `5` is a square in `ZMod p`. -/
@[blueprint "thm:rh-connect-orderladder-golden-root-iff-issquare-five"]
theorem golden_root_iff_isSquare_five {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∃ t : ZMod p, t ^ 2 + t - 1 = 0) ↔ IsSquare (5 : ZMod p) := by p2m_exact_reverting @P2MW.S_RH_Connect_OrderLadder_golden_root_iff_isSquare_five.solution

end

end RH.Connect.OrderLadder
