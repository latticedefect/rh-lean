import Mathlib
import Definitions.Def_AlgebraicCurve_IsCurveOver
import Definitions.Def_AlgebraicCurve_AdelicIndex
import Definitions.Def_AlgebraicCurve_Repartitions

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

theorem AlgebraicCurve.card_sub_one_mul_card_effectiveDivisors_eq
    (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    [AlgebraicCurve.IsCurveOver k F] [Algebra.EssFiniteType k F]
    (hC : AlgebraicCurve.ConstantsAreBase k F) :
    ∃ N : ℕ, AlgebraicCurve.genusFF k F ≤ N ∧ ∀ n : ℕ, N ≤ n →
      (∃ D : AlgebraicCurve.Divisor k F, AlgebraicCurve.Divisor.degree D = (n : ℤ)) →
        (Nat.card k - 1) * Nat.card {D : AlgebraicCurve.Divisor k F //
            0 ≤ D ∧ AlgebraicCurve.Divisor.degree D = (n : ℤ)} =
          Nat.card (AlgebraicCurve.Pic0 k F) *
            (Nat.card k ^ (n + 1 - AlgebraicCurve.genusFF k F) - 1) := by sorry
