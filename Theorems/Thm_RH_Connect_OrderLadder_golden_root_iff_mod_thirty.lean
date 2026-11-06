-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean@3fa75e06 (whole file; commit 3fa75e06, order ladder, A5 clause of galoisImage_cases) :: RH.Connect.OrderLadder.golden_root_iff_mod_thirty
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean; laid out at the pin as module Plans.Nov01.OrderLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_OrderLadder_golden_root_iff_mod_thirty
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Basic

namespace RH.Connect.OrderLadder

section
open Matrix
open scoped Quaternion

/-- For a prime ℓ>5, the golden equation has a root mod ℓ exactly when ℓ mod 30 is 1, 11, 19 or 29. -/
@[blueprint "thm:rh-connect-orderladder-golden-root-iff-mod-thirty"]
theorem golden_root_iff_mod_thirty (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (h5 : 5 < ℓ) :
    (∃ t : ZMod ℓ, t ^ 2 + t - 1 = 0) ↔ ℓ % 30 ∈ ({1, 11, 19, 29} : Finset ℕ) := by p2m_exact_reverting @P2MW.S_RH_Connect_OrderLadder_golden_root_iff_mod_thirty.solution

end

end RH.Connect.OrderLadder
