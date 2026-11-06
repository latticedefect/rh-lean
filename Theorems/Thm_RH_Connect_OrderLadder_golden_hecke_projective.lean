-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean@3fa75e06 (whole file; commit 3fa75e06, order ladder, A5 clause of galoisImage_cases) :: RH.Connect.OrderLadder.golden_hecke_projective
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean; laid out at the pin as module Plans.Nov01.OrderLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_OrderLadder_golden_hecke_projective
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
variable {K : Type*} [Field K]

/-- In a commutative ring, if `lam ^ 2 + lam - 1 = 0` then `lam ^ 4 - 3 * p * lam ^ 2 + p ^ 2 = (p - 1) * (3 * lam + p - 2)`. -/
@[blueprint "thm:rh-connect-orderladder-golden-hecke-projective"]
theorem golden_hecke_projective {R : Type*} [CommRing R] (lam p : R) (h : lam ^ 2 + lam - 1 = 0) :
    lam ^ 4 - 3 * p * lam ^ 2 + p ^ 2 = (p - 1) * (3 * lam + p - 2) := by p2m_exact_reverting @P2MW.S_RH_Connect_OrderLadder_golden_hecke_projective.solution

end

end RH.Connect.OrderLadder
