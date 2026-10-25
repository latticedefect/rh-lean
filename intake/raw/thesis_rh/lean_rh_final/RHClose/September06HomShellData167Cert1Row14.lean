/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row14
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_mul_scaledInverse_row_14_col_0 :
    hessianRow14 (0 : ClassIndex) * scaledInverseRow14 (0 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_14_col_1 :
    hessianRow14 (1 : ClassIndex) * scaledInverseRow14 (1 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_14_col_2 :
    hessianRow14 (2 : ClassIndex) * scaledInverseRow14 (2 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_14_col_3 :
    hessianRow14 (3 : ClassIndex) * scaledInverseRow14 (3 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_14_col_4 :
    hessianRow14 (4 : ClassIndex) * scaledInverseRow14 (4 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_14_col_5 :
    hessianRow14 (5 : ClassIndex) * scaledInverseRow14 (5 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_14_col_6 :
    hessianRow14 (6 : ClassIndex) * scaledInverseRow14 (6 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_14_col_7 :
    hessianRow14 (7 : ClassIndex) * scaledInverseRow14 (7 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_14_col_8 :
    hessianRow14 (8 : ClassIndex) * scaledInverseRow14 (8 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_14_col_9 :
    hessianRow14 (9 : ClassIndex) * scaledInverseRow14 (9 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_14_col_10 :
    hessianRow14 (10 : ClassIndex) * scaledInverseRow14 (10 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_14_col_11 :
    hessianRow14 (11 : ClassIndex) * scaledInverseRow14 (11 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_14_col_12 :
    hessianRow14 (12 : ClassIndex) * scaledInverseRow14 (12 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_14_col_13 :
    hessianRow14 (13 : ClassIndex) * scaledInverseRow14 (13 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_14_col_14 :
    hessianRow14 (14 : ClassIndex) * scaledInverseRow14 (14 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_14 :
    ∀ j, hessianRow14 j * scaledInverseRow14 j =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) := by
  intro j
  fin_cases j
  exact certificate_hessian_mul_scaledInverse_row_14_col_0
  exact certificate_hessian_mul_scaledInverse_row_14_col_1
  exact certificate_hessian_mul_scaledInverse_row_14_col_2
  exact certificate_hessian_mul_scaledInverse_row_14_col_3
  exact certificate_hessian_mul_scaledInverse_row_14_col_4
  exact certificate_hessian_mul_scaledInverse_row_14_col_5
  exact certificate_hessian_mul_scaledInverse_row_14_col_6
  exact certificate_hessian_mul_scaledInverse_row_14_col_7
  exact certificate_hessian_mul_scaledInverse_row_14_col_8
  exact certificate_hessian_mul_scaledInverse_row_14_col_9
  exact certificate_hessian_mul_scaledInverse_row_14_col_10
  exact certificate_hessian_mul_scaledInverse_row_14_col_11
  exact certificate_hessian_mul_scaledInverse_row_14_col_12
  exact certificate_hessian_mul_scaledInverse_row_14_col_13
  exact certificate_hessian_mul_scaledInverse_row_14_col_14

end RHClose.HomShellData167
