-- GENERATED statement from intake/raw/plans_2026-11-01/golden5/GoldenFive.lean@12f9622 (whole file; namespace RH.Thesis.GoldenFive) :: RH.Thesis.GoldenFive.golden_trace_of_order_five
-- (intake copy intake/raw/plans_2026-11-01/golden5/GoldenFive.lean; laid out at the pin as module Plans.Nov01.GoldenFive = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_GoldenFive_golden_trace_of_order_five
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

namespace RH.Thesis.GoldenFive

section
open Matrix

/-- **The golden pair is the trace of an order-5 element.** -/
@[blueprint "thm:thesis-goldenfive-golden-trace-of-order-five"]
theorem golden_trace_of_order_five {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K)
    (hdet : A.det = 1) (h5 : A ^ 5 = 1) (h1 : A ≠ 1) : A.trace ^ 2 + A.trace - 1 = 0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_GoldenFive_golden_trace_of_order_five.solution

end

end RH.Thesis.GoldenFive
