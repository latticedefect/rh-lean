/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row7
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_mul_scaledInverse_row_7_col_0 :
    hessianRow7 (0 : ClassIndex) * scaledInverseRow7 (0 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_7_col_1 :
    hessianRow7 (1 : ClassIndex) * scaledInverseRow7 (1 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_7_col_2 :
    hessianRow7 (2 : ClassIndex) * scaledInverseRow7 (2 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_7_col_3 :
    hessianRow7 (3 : ClassIndex) * scaledInverseRow7 (3 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_7_col_4 :
    hessianRow7 (4 : ClassIndex) * scaledInverseRow7 (4 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_7_col_5 :
    hessianRow7 (5 : ClassIndex) * scaledInverseRow7 (5 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_7_col_6 :
    hessianRow7 (6 : ClassIndex) * scaledInverseRow7 (6 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_7_col_7 :
    hessianRow7 (7 : ClassIndex) * scaledInverseRow7 (7 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_7_col_8 :
    hessianRow7 (8 : ClassIndex) * scaledInverseRow7 (8 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_7_col_9 :
    hessianRow7 (9 : ClassIndex) * scaledInverseRow7 (9 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_7_col_10 :
    hessianRow7 (10 : ClassIndex) * scaledInverseRow7 (10 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_7_col_11 :
    hessianRow7 (11 : ClassIndex) * scaledInverseRow7 (11 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_7_col_12 :
    hessianRow7 (12 : ClassIndex) * scaledInverseRow7 (12 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_7_col_13 :
    hessianRow7 (13 : ClassIndex) * scaledInverseRow7 (13 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_7_col_14 :
    hessianRow7 (14 : ClassIndex) * scaledInverseRow7 (14 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_7 :
    ∀ j, hessianRow7 j * scaledInverseRow7 j =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) := by
  intro j
  fin_cases j
  exact certificate_hessian_mul_scaledInverse_row_7_col_0
  exact certificate_hessian_mul_scaledInverse_row_7_col_1
  exact certificate_hessian_mul_scaledInverse_row_7_col_2
  exact certificate_hessian_mul_scaledInverse_row_7_col_3
  exact certificate_hessian_mul_scaledInverse_row_7_col_4
  exact certificate_hessian_mul_scaledInverse_row_7_col_5
  exact certificate_hessian_mul_scaledInverse_row_7_col_6
  exact certificate_hessian_mul_scaledInverse_row_7_col_7
  exact certificate_hessian_mul_scaledInverse_row_7_col_8
  exact certificate_hessian_mul_scaledInverse_row_7_col_9
  exact certificate_hessian_mul_scaledInverse_row_7_col_10
  exact certificate_hessian_mul_scaledInverse_row_7_col_11
  exact certificate_hessian_mul_scaledInverse_row_7_col_12
  exact certificate_hessian_mul_scaledInverse_row_7_col_13
  exact certificate_hessian_mul_scaledInverse_row_7_col_14

end RHClose.HomShellData167
