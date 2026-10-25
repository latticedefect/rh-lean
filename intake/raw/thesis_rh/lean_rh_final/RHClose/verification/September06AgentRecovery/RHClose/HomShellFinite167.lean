/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.QuadraticShellBound
import RHClose.HomShellData167
import ClassicalRH.BrandtData

/-!
# Complete finite degree-two Hom shells at p = 167

The coefficient boxes in this file are certified complete by the saved
positive quaternion norm factorization and scaled inverse.  The final count
is computed from those boxes by ordinary kernel reduction and only then
compared with the active `ClassicalRH.BrandtData.B167` matrix.
-/

namespace RHClose.HomShellFinite167

open scoped BigOperators Matrix
open Matrix
open RHClose.HomShellData167

/-- Pointwise form of the saved quaternion norm factorization. -/
theorem hessian_factorization_pointwise :
    ∀ i j k l,
      latticeNorm i j * hessian i j k l =
        2 * ∑ a, homBasis i j k a * (normDiagonal a a) * homBasis i j l a := by
  intro i j k l
  have h := congrFun (congrFun (hessian_basis_factorization i j) k) l
  simpa [Matrix.mul_apply, normDiagonal, mul_assoc] using h

/-- All four diagonal coefficients of the ambient quaternion norm are positive. -/
theorem normDiagonal_diag_nonneg : ∀ a, 0 ≤ normDiagonal a a := by decide

/-- Each concrete normalized Hessian has nonnegative quadratic value on `ℤ⁴`. -/
theorem hessian_quadraticValue_nonneg (i j : ClassIndex) :
    ∀ z, 0 ≤ RHClose.quadraticValue (hessian i j) z := by
  exact RHClose.quadraticValue_nonneg_of_scaled_sos
    (hessian i j) (homBasis i j) (fun a => normDiagonal a a) (latticeNorm i j)
    (latticeNorm_pos i j) normDiagonal_diag_nonneg
    (hessian_factorization_pointwise i j)

/-- The finite coefficient box filtered by the degree-two equation `zᵀHz = 4`. -/
def homShell (i j : ClassIndex) : Finset (Coordinate → ℤ) :=
  RHClose.quadraticShell (hessian i j) 4 (coordinateBound i j)

/-- The finite shell contains every integral solution of `zᵀHz = 4`. -/
theorem mem_homShell_iff (i j : ClassIndex) (z : Coordinate → ℤ) :
    z ∈ homShell i j ↔ RHClose.quadraticValue (hessian i j) z = 4 := by
  unfold homShell
  apply RHClose.mem_quadraticShell_iff_of_scaled_inverse
      (hessian i j) (scaledInverse i j) 167 4 (coordinateBound i j) z
  · intro k l
    simpa using congrFun (congrFun (hessian_symmetric i j) l) k
  · exact hessian_mul_scaledInverse i j
  · exact hessian_quadraticValue_nonneg i j
  · norm_num
  · exact scaledInverse_diagonal_pos i j
  · exact coordinateBound_nonneg i j
  · intro k
    simpa [mul_comm] using coordinateBound_tight i j k

/--
The independently generated degree-two shell cardinalities recover the active
Brandt matrix with the Eichler target weight `2 w_j`.
-/
set_option maxHeartbeats 2000000 in
theorem homShell_card_eq_brandt :
    ∀ i j, ((homShell i j).card : ℤ) =
      2 * ClassicalRH.BrandtData.eichlerWeights j *
        ClassicalRH.BrandtData.B167 i j := by
  decide

end RHClose.HomShellFinite167
