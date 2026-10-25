/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row5
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_mul_scaledInverse_row_5_col_0 :
    hessianRow5 (0 : ClassIndex) * scaledInverseRow5 (0 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_5_col_1 :
    hessianRow5 (1 : ClassIndex) * scaledInverseRow5 (1 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_5_col_2 :
    hessianRow5 (2 : ClassIndex) * scaledInverseRow5 (2 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_5_col_3 :
    hessianRow5 (3 : ClassIndex) * scaledInverseRow5 (3 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_5_col_4 :
    hessianRow5 (4 : ClassIndex) * scaledInverseRow5 (4 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_5_col_5 :
    hessianRow5 (5 : ClassIndex) * scaledInverseRow5 (5 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_5_col_6 :
    hessianRow5 (6 : ClassIndex) * scaledInverseRow5 (6 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_5_col_7 :
    hessianRow5 (7 : ClassIndex) * scaledInverseRow5 (7 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_5_col_8 :
    hessianRow5 (8 : ClassIndex) * scaledInverseRow5 (8 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_5_col_9 :
    hessianRow5 (9 : ClassIndex) * scaledInverseRow5 (9 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_5_col_10 :
    hessianRow5 (10 : ClassIndex) * scaledInverseRow5 (10 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_5_col_11 :
    hessianRow5 (11 : ClassIndex) * scaledInverseRow5 (11 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_5_col_12 :
    hessianRow5 (12 : ClassIndex) * scaledInverseRow5 (12 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_5_col_13 :
    hessianRow5 (13 : ClassIndex) * scaledInverseRow5 (13 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_5_col_14 :
    hessianRow5 (14 : ClassIndex) * scaledInverseRow5 (14 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_5 :
    ∀ j, hessianRow5 j * scaledInverseRow5 j =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) := by
  intro j
  fin_cases j
  exact certificate_hessian_mul_scaledInverse_row_5_col_0
  exact certificate_hessian_mul_scaledInverse_row_5_col_1
  exact certificate_hessian_mul_scaledInverse_row_5_col_2
  exact certificate_hessian_mul_scaledInverse_row_5_col_3
  exact certificate_hessian_mul_scaledInverse_row_5_col_4
  exact certificate_hessian_mul_scaledInverse_row_5_col_5
  exact certificate_hessian_mul_scaledInverse_row_5_col_6
  exact certificate_hessian_mul_scaledInverse_row_5_col_7
  exact certificate_hessian_mul_scaledInverse_row_5_col_8
  exact certificate_hessian_mul_scaledInverse_row_5_col_9
  exact certificate_hessian_mul_scaledInverse_row_5_col_10
  exact certificate_hessian_mul_scaledInverse_row_5_col_11
  exact certificate_hessian_mul_scaledInverse_row_5_col_12
  exact certificate_hessian_mul_scaledInverse_row_5_col_13
  exact certificate_hessian_mul_scaledInverse_row_5_col_14

end RHClose.HomShellData167
