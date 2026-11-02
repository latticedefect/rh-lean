import Mathlib
import Definitions.Def_AlgebraicCurve_IsCurveOver
import Definitions.Def_AlgebraicCurve_AdelicIndex

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

theorem AlgebraicCurve.exists_sub_le_sum_divisors_mul_card_places
    (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    [AlgebraicCurve.IsCurveOver k F] [Algebra.EssFiniteType k F]
    (hC : AlgebraicCurve.ConstantsAreBase k F) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : ℝ, ∀ r : ℕ, 0 < r → m ∣ r →
      (Nat.card k : ℝ) ^ r + 1 - c * Real.sqrt (Nat.card k : ℝ) ^ r ≤
        ((∑ d ∈ Nat.divisors r,
            d * Nat.card {v : AlgebraicCurve.Place k F | v.deg = d} : ℕ) : ℝ) := by sorry
