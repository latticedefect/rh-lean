-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean@3fa75e06 (whole file; commit 3fa75e06, order ladder, A5 clause of galoisImage_cases) :: RH.Connect.OrderLadder.not_isSquare_five_rat
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean; laid out at the pin as module Plans.Nov01.OrderLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_OrderLadder_not_isSquare_five_rat
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.OrderLadder

section
open Matrix
open scoped Quaternion

/-- `¬ IsSquare (5 : ℚ)`. -/
@[blueprint "thm:rh-connect-orderladder-not-issquare-five-rat"]
theorem not_isSquare_five_rat : ¬ IsSquare (5 : ℚ) := by p2m_exact_reverting @P2MW.S_RH_Connect_OrderLadder_not_isSquare_five_rat.solution

end

end RH.Connect.OrderLadder
