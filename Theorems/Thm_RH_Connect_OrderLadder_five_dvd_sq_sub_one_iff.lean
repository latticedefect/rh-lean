-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean@3fa75e06 (whole file; commit 3fa75e06, order ladder, A5 clause of galoisImage_cases) :: RH.Connect.OrderLadder.five_dvd_sq_sub_one_iff
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean; laid out at the pin as module Plans.Nov01.OrderLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_OrderLadder_five_dvd_sq_sub_one_iff
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Connect.OrderLadder

section
open Matrix
open scoped Quaternion

/-- For `ℓ ≥ 1`, `5 ∣ ℓ ^ 2 - 1` iff `ℓ % 5 = 1` or `ℓ % 5 = 4`. -/
@[blueprint "thm:rh-connect-orderladder-five-dvd-sq-sub-one-iff"]
theorem five_dvd_sq_sub_one_iff (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : 5 ∣ ℓ ^ 2 - 1 ↔ (ℓ % 5 = 1 ∨ ℓ % 5 = 4) := by p2m_exact_reverting @P2MW.S_RH_Connect_OrderLadder_five_dvd_sq_sub_one_iff.solution

end

end RH.Connect.OrderLadder
