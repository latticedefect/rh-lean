-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean@3fa75e06 (whole file; commit 3fa75e06, order ladder, A5 clause of galoisImage_cases) :: RH.Connect.OrderLadder.pow_six_of
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean; laid out at the pin as module Plans.Nov01.OrderLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_OrderLadder_pow_six_of
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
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
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- If `x * x = t • x - d • 1` then `x ^ 6 = (t ^ 5 - 4 * d * t ^ 3 + 3 * d ^ 2 * t) • x - (d * (t ^ 4 - 3 * d * t ^ 2 + d ^ 2)) • 1`. -/
@[blueprint "thm:rh-connect-orderladder-pow-six-of"]
lemma pow_six_of {x : A} {t d : K} (h : x * x = t • x - d • (1 : A)) :
    x ^ 6 = (t ^ 5 - 4 * d * t ^ 3 + 3 * d ^ 2 * t) • x - (d * (t ^ 4 - 3 * d * t ^ 2 + d ^ 2)) • (1 : A) := by p2m_exact_reverting @P2MW.S_RH_Connect_OrderLadder_pow_six_of.solution

end

end RH.Connect.OrderLadder
