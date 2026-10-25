/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row8
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_mul_scaledInverse_row_8_col_0 :
    hessianRow8 (0 : ClassIndex) * scaledInverseRow8 (0 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_8_col_1 :
    hessianRow8 (1 : ClassIndex) * scaledInverseRow8 (1 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_8_col_2 :
    hessianRow8 (2 : ClassIndex) * scaledInverseRow8 (2 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_8_col_3 :
    hessianRow8 (3 : ClassIndex) * scaledInverseRow8 (3 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_8_col_4 :
    hessianRow8 (4 : ClassIndex) * scaledInverseRow8 (4 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_8_col_5 :
    hessianRow8 (5 : ClassIndex) * scaledInverseRow8 (5 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_8_col_6 :
    hessianRow8 (6 : ClassIndex) * scaledInverseRow8 (6 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_8_col_7 :
    hessianRow8 (7 : ClassIndex) * scaledInverseRow8 (7 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_8_col_8 :
    hessianRow8 (8 : ClassIndex) * scaledInverseRow8 (8 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_8_col_9 :
    hessianRow8 (9 : ClassIndex) * scaledInverseRow8 (9 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_8_col_10 :
    hessianRow8 (10 : ClassIndex) * scaledInverseRow8 (10 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_8_col_11 :
    hessianRow8 (11 : ClassIndex) * scaledInverseRow8 (11 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_8_col_12 :
    hessianRow8 (12 : ClassIndex) * scaledInverseRow8 (12 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_8_col_13 :
    hessianRow8 (13 : ClassIndex) * scaledInverseRow8 (13 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_8_col_14 :
    hessianRow8 (14 : ClassIndex) * scaledInverseRow8 (14 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_8 :
    ∀ j, hessianRow8 j * scaledInverseRow8 j =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) := by
  intro j
  fin_cases j
  exact certificate_hessian_mul_scaledInverse_row_8_col_0
  exact certificate_hessian_mul_scaledInverse_row_8_col_1
  exact certificate_hessian_mul_scaledInverse_row_8_col_2
  exact certificate_hessian_mul_scaledInverse_row_8_col_3
  exact certificate_hessian_mul_scaledInverse_row_8_col_4
  exact certificate_hessian_mul_scaledInverse_row_8_col_5
  exact certificate_hessian_mul_scaledInverse_row_8_col_6
  exact certificate_hessian_mul_scaledInverse_row_8_col_7
  exact certificate_hessian_mul_scaledInverse_row_8_col_8
  exact certificate_hessian_mul_scaledInverse_row_8_col_9
  exact certificate_hessian_mul_scaledInverse_row_8_col_10
  exact certificate_hessian_mul_scaledInverse_row_8_col_11
  exact certificate_hessian_mul_scaledInverse_row_8_col_12
  exact certificate_hessian_mul_scaledInverse_row_8_col_13
  exact certificate_hessian_mul_scaledInverse_row_8_col_14

end RHClose.HomShellData167
