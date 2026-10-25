/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row1
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_mul_scaledInverse_row_1_col_0 :
    hessianRow1 (0 : ClassIndex) * scaledInverseRow1 (0 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_1_col_1 :
    hessianRow1 (1 : ClassIndex) * scaledInverseRow1 (1 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_1_col_2 :
    hessianRow1 (2 : ClassIndex) * scaledInverseRow1 (2 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_1_col_3 :
    hessianRow1 (3 : ClassIndex) * scaledInverseRow1 (3 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_1_col_4 :
    hessianRow1 (4 : ClassIndex) * scaledInverseRow1 (4 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_1_col_5 :
    hessianRow1 (5 : ClassIndex) * scaledInverseRow1 (5 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_1_col_6 :
    hessianRow1 (6 : ClassIndex) * scaledInverseRow1 (6 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_1_col_7 :
    hessianRow1 (7 : ClassIndex) * scaledInverseRow1 (7 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_1_col_8 :
    hessianRow1 (8 : ClassIndex) * scaledInverseRow1 (8 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_1_col_9 :
    hessianRow1 (9 : ClassIndex) * scaledInverseRow1 (9 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_1_col_10 :
    hessianRow1 (10 : ClassIndex) * scaledInverseRow1 (10 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_1_col_11 :
    hessianRow1 (11 : ClassIndex) * scaledInverseRow1 (11 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_1_col_12 :
    hessianRow1 (12 : ClassIndex) * scaledInverseRow1 (12 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_1_col_13 :
    hessianRow1 (13 : ClassIndex) * scaledInverseRow1 (13 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_1_col_14 :
    hessianRow1 (14 : ClassIndex) * scaledInverseRow1 (14 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_1 :
    ∀ j, hessianRow1 j * scaledInverseRow1 j =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) := by
  intro j
  fin_cases j
  exact certificate_hessian_mul_scaledInverse_row_1_col_0
  exact certificate_hessian_mul_scaledInverse_row_1_col_1
  exact certificate_hessian_mul_scaledInverse_row_1_col_2
  exact certificate_hessian_mul_scaledInverse_row_1_col_3
  exact certificate_hessian_mul_scaledInverse_row_1_col_4
  exact certificate_hessian_mul_scaledInverse_row_1_col_5
  exact certificate_hessian_mul_scaledInverse_row_1_col_6
  exact certificate_hessian_mul_scaledInverse_row_1_col_7
  exact certificate_hessian_mul_scaledInverse_row_1_col_8
  exact certificate_hessian_mul_scaledInverse_row_1_col_9
  exact certificate_hessian_mul_scaledInverse_row_1_col_10
  exact certificate_hessian_mul_scaledInverse_row_1_col_11
  exact certificate_hessian_mul_scaledInverse_row_1_col_12
  exact certificate_hessian_mul_scaledInverse_row_1_col_13
  exact certificate_hessian_mul_scaledInverse_row_1_col_14

end RHClose.HomShellData167
