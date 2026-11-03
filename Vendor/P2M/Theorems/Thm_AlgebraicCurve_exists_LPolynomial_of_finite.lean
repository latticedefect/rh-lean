import Mathlib
import Vendor.FLT.Definitions.Def_AlgebraicCurve_IsCurveOver
import Vendor.P2M.Definitions.Def_AlgebraicCurve_AdelicIndex
import P2M.Util
import Vendor.P2M.Sol.S_AlgebraicCurve_exists_LPolynomial_of_finite

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

theorem AlgebraicCurve.exists_LPolynomial_of_finite
    (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    [AlgebraicCurve.IsCurveOver k F] [Algebra.EssFiniteType k F]
    (hC : AlgebraicCurve.ConstantsAreBase k F) :
    ∃ L : Polynomial ℤ,
      L.natDegree ≤ 2 * AlgebraicCurve.genusFF k F ∧
      L.coeff 0 = 1 ∧
      (∀ i ≤ 2 * AlgebraicCurve.genusFF k F,
        L.coeff (2 * AlgebraicCurve.genusFF k F - i) * (Nat.card k : ℤ) ^ i =
          (Nat.card k : ℤ) ^ AlgebraicCurve.genusFF k F * L.coeff i) ∧
      (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card k : ℤ) * PowerSeries.X) *
          PowerSeries.mk (fun n : ℕ =>
            (Nat.card {D : AlgebraicCurve.Divisor k F //
                0 ≤ D ∧ AlgebraicCurve.Divisor.degree D = (n : ℤ)} : ℤ)) =
        (L : PowerSeries ℤ) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_exists_LPolynomial_of_finite.solution
