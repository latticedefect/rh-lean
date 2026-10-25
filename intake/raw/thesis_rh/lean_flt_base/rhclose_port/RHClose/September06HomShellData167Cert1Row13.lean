/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row13
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_mul_scaledInverse_row_13_col_0 :
    hessianRow13 (0 : ClassIndex) * scaledInverseRow13 (0 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_13_col_1 :
    hessianRow13 (1 : ClassIndex) * scaledInverseRow13 (1 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_13_col_2 :
    hessianRow13 (2 : ClassIndex) * scaledInverseRow13 (2 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_13_col_3 :
    hessianRow13 (3 : ClassIndex) * scaledInverseRow13 (3 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_13_col_4 :
    hessianRow13 (4 : ClassIndex) * scaledInverseRow13 (4 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_13_col_5 :
    hessianRow13 (5 : ClassIndex) * scaledInverseRow13 (5 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_13_col_6 :
    hessianRow13 (6 : ClassIndex) * scaledInverseRow13 (6 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_13_col_7 :
    hessianRow13 (7 : ClassIndex) * scaledInverseRow13 (7 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_13_col_8 :
    hessianRow13 (8 : ClassIndex) * scaledInverseRow13 (8 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_13_col_9 :
    hessianRow13 (9 : ClassIndex) * scaledInverseRow13 (9 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_13_col_10 :
    hessianRow13 (10 : ClassIndex) * scaledInverseRow13 (10 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_13_col_11 :
    hessianRow13 (11 : ClassIndex) * scaledInverseRow13 (11 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_13_col_12 :
    hessianRow13 (12 : ClassIndex) * scaledInverseRow13 (12 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_13_col_13 :
    hessianRow13 (13 : ClassIndex) * scaledInverseRow13 (13 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_13_col_14 :
    hessianRow13 (14 : ClassIndex) * scaledInverseRow13 (14 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_13 :
    ∀ j, hessianRow13 j * scaledInverseRow13 j =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) := by
  intro j
  fin_cases j
  exact certificate_hessian_mul_scaledInverse_row_13_col_0
  exact certificate_hessian_mul_scaledInverse_row_13_col_1
  exact certificate_hessian_mul_scaledInverse_row_13_col_2
  exact certificate_hessian_mul_scaledInverse_row_13_col_3
  exact certificate_hessian_mul_scaledInverse_row_13_col_4
  exact certificate_hessian_mul_scaledInverse_row_13_col_5
  exact certificate_hessian_mul_scaledInverse_row_13_col_6
  exact certificate_hessian_mul_scaledInverse_row_13_col_7
  exact certificate_hessian_mul_scaledInverse_row_13_col_8
  exact certificate_hessian_mul_scaledInverse_row_13_col_9
  exact certificate_hessian_mul_scaledInverse_row_13_col_10
  exact certificate_hessian_mul_scaledInverse_row_13_col_11
  exact certificate_hessian_mul_scaledInverse_row_13_col_12
  exact certificate_hessian_mul_scaledInverse_row_13_col_13
  exact certificate_hessian_mul_scaledInverse_row_13_col_14

end RHClose.HomShellData167
