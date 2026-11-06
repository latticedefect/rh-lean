-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean@3fa75e06 (whole file; commit 3fa75e06, order ladder, A5 clause of galoisImage_cases) :: RH.Connect.OrderLadder.exists_order_five_zmod_iff
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean; laid out at the pin as module Plans.Nov01.OrderLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_OrderLadder_exists_order_five_zmod_iff
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Basic

namespace RH.Connect.OrderLadder

section
open Matrix
open scoped Quaternion

/-- SL2 over the field with ℓ elements has an element of order 5 exactly when ℓ = 5 or 5 divides $\ell^2-1$. -/
@[blueprint "thm:rh-connect-orderladder-exists-order-five-zmod-iff"]
theorem exists_order_five_zmod_iff (ℓ : ℕ) [Fact ℓ.Prime] :
    (∃ A : Matrix (Fin 2) (Fin 2) (ZMod ℓ), A.det = 1 ∧ A ^ 5 = 1 ∧ A ≠ 1) ↔ (ℓ = 5 ∨ 5 ∣ ℓ ^ 2 - 1) := by p2m_exact_reverting @P2MW.S_RH_Connect_OrderLadder_exists_order_five_zmod_iff.solution

end

end RH.Connect.OrderLadder
