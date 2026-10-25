/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row2
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_mul_scaledInverse_row_2_col_0 :
    hessianRow2 (0 : ClassIndex) * scaledInverseRow2 (0 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_2_col_1 :
    hessianRow2 (1 : ClassIndex) * scaledInverseRow2 (1 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_2_col_2 :
    hessianRow2 (2 : ClassIndex) * scaledInverseRow2 (2 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_2_col_3 :
    hessianRow2 (3 : ClassIndex) * scaledInverseRow2 (3 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_2_col_4 :
    hessianRow2 (4 : ClassIndex) * scaledInverseRow2 (4 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_2_col_5 :
    hessianRow2 (5 : ClassIndex) * scaledInverseRow2 (5 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_2_col_6 :
    hessianRow2 (6 : ClassIndex) * scaledInverseRow2 (6 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_2_col_7 :
    hessianRow2 (7 : ClassIndex) * scaledInverseRow2 (7 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_2_col_8 :
    hessianRow2 (8 : ClassIndex) * scaledInverseRow2 (8 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_2_col_9 :
    hessianRow2 (9 : ClassIndex) * scaledInverseRow2 (9 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_2_col_10 :
    hessianRow2 (10 : ClassIndex) * scaledInverseRow2 (10 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_2_col_11 :
    hessianRow2 (11 : ClassIndex) * scaledInverseRow2 (11 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_2_col_12 :
    hessianRow2 (12 : ClassIndex) * scaledInverseRow2 (12 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_2_col_13 :
    hessianRow2 (13 : ClassIndex) * scaledInverseRow2 (13 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_2_col_14 :
    hessianRow2 (14 : ClassIndex) * scaledInverseRow2 (14 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_2 :
    ∀ j, hessianRow2 j * scaledInverseRow2 j =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) := by
  intro j
  fin_cases j
  exact certificate_hessian_mul_scaledInverse_row_2_col_0
  exact certificate_hessian_mul_scaledInverse_row_2_col_1
  exact certificate_hessian_mul_scaledInverse_row_2_col_2
  exact certificate_hessian_mul_scaledInverse_row_2_col_3
  exact certificate_hessian_mul_scaledInverse_row_2_col_4
  exact certificate_hessian_mul_scaledInverse_row_2_col_5
  exact certificate_hessian_mul_scaledInverse_row_2_col_6
  exact certificate_hessian_mul_scaledInverse_row_2_col_7
  exact certificate_hessian_mul_scaledInverse_row_2_col_8
  exact certificate_hessian_mul_scaledInverse_row_2_col_9
  exact certificate_hessian_mul_scaledInverse_row_2_col_10
  exact certificate_hessian_mul_scaledInverse_row_2_col_11
  exact certificate_hessian_mul_scaledInverse_row_2_col_12
  exact certificate_hessian_mul_scaledInverse_row_2_col_13
  exact certificate_hessian_mul_scaledInverse_row_2_col_14

end RHClose.HomShellData167
