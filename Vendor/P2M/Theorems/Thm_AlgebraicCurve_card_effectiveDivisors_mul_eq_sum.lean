import Mathlib
import Vendor.FLT.Definitions.Def_AlgebraicCurve_IsCurveOver
import Vendor.P2M.Definitions.Def_AlgebraicCurve_AdelicIndex
import P2M.Util
import Vendor.P2M.Sol.S_AlgebraicCurve_card_effectiveDivisors_mul_eq_sum

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

theorem AlgebraicCurve.card_effectiveDivisors_mul_eq_sum
    (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    [AlgebraicCurve.IsCurveOver k F] [Algebra.EssFiniteType k F] (n : ℕ) :
    n * Nat.card {D : AlgebraicCurve.Divisor k F //
        0 ≤ D ∧ AlgebraicCurve.Divisor.degree D = (n : ℤ)} =
      ∑ r ∈ Finset.Icc 1 n,
        (∑ d ∈ Nat.divisors r, d * Nat.card {v : AlgebraicCurve.Place k F | v.deg = d}) *
          Nat.card {D : AlgebraicCurve.Divisor k F //
            0 ≤ D ∧ AlgebraicCurve.Divisor.degree D = ((n - r : ℕ) : ℤ)} := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_card_effectiveDivisors_mul_eq_sum.solution
