-- GENERATED statement from intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean@3fa75e06 (whole file; commit 3fa75e06, order ladder, A5 clause of galoisImage_cases) :: RH.Connect.OrderLadder.coeff_eq_zero_of_nonScalar
-- (intake copy intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean; laid out at the pin as module Plans.Nov01.OrderLadder = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connect_OrderLadder_coeff_eq_zero_of_nonScalar
import Definitions.Def_RH_Lattice_OrderLadder
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Nontrivial.Defs

namespace RH.Connect.OrderLadder

section
open Matrix
open scoped Quaternion
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- If `x` is not a scalar multiple of `1` in a nontrivial `K`-algebra and `a • x = b • 1`, then `a = 0` and `b = 0`. -/
@[blueprint "thm:rh-connect-orderladder-coeff-eq-zero-of-nonscalar"]
lemma coeff_eq_zero_of_nonScalar [Nontrivial A] {x : A} (hx : NonScalar (K := K) x) {a b : K}
    (h : a • x = b • (1 : A)) : a = 0 ∧ b = 0 := by p2m_exact_reverting @P2MW.S_RH_Connect_OrderLadder_coeff_eq_zero_of_nonScalar.solution

end

end RH.Connect.OrderLadder
