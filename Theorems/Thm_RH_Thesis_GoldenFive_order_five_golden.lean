-- GENERATED statement from intake/raw/plans_2026-11-01/golden5/GoldenFive.lean@12f9622 (whole file; namespace RH.Thesis.GoldenFive) :: RH.Thesis.GoldenFive.order_five_golden
-- (intake copy intake/raw/plans_2026-11-01/golden5/GoldenFive.lean; laid out at the pin as module Plans.Nov01.GoldenFive = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_GoldenFive_order_five_golden
import Definitions.Def_RH_Thesis_GoldenFive
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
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

/-- **One polynomial, three places.** `X² + X − 1` kills: the trace of any order-5 element of `SL₂`, the E₈ Coxeter-power
operator `C⁶ + C⁻⁶`, and `B₂(167)` on its golden (W = −1) vectors. -/
@[blueprint "thm:thesis-goldenfive-order-five-golden"]
theorem order_five_golden :
    (∀ {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K), A.det = 1 → A ^ 5 = 1 → A ≠ 1 →
        A.trace ^ 2 + A.trace - 1 = 0) ∧
      goldE8 * goldE8 + goldE8 - 1 = 0 ∧
      (brandt167 * brandt167 + brandt167 - 1) *ᵥ gold1 = 0 ∧
      (brandt167 * brandt167 + brandt167 - 1) *ᵥ gold2 = 0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_GoldenFive_order_five_golden.solution

end

end RH.Thesis.GoldenFive
