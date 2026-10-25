/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row12
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_mul_scaledInverse_row_12_col_0 :
    hessianRow12 (0 : ClassIndex) * scaledInverseRow12 (0 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_12_col_1 :
    hessianRow12 (1 : ClassIndex) * scaledInverseRow12 (1 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_12_col_2 :
    hessianRow12 (2 : ClassIndex) * scaledInverseRow12 (2 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_12_col_3 :
    hessianRow12 (3 : ClassIndex) * scaledInverseRow12 (3 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_12_col_4 :
    hessianRow12 (4 : ClassIndex) * scaledInverseRow12 (4 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_12_col_5 :
    hessianRow12 (5 : ClassIndex) * scaledInverseRow12 (5 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_12_col_6 :
    hessianRow12 (6 : ClassIndex) * scaledInverseRow12 (6 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_12_col_7 :
    hessianRow12 (7 : ClassIndex) * scaledInverseRow12 (7 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_12_col_8 :
    hessianRow12 (8 : ClassIndex) * scaledInverseRow12 (8 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_12_col_9 :
    hessianRow12 (9 : ClassIndex) * scaledInverseRow12 (9 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_12_col_10 :
    hessianRow12 (10 : ClassIndex) * scaledInverseRow12 (10 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_12_col_11 :
    hessianRow12 (11 : ClassIndex) * scaledInverseRow12 (11 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_12_col_12 :
    hessianRow12 (12 : ClassIndex) * scaledInverseRow12 (12 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_12_col_13 :
    hessianRow12 (13 : ClassIndex) * scaledInverseRow12 (13 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_12_col_14 :
    hessianRow12 (14 : ClassIndex) * scaledInverseRow12 (14 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_12 :
    ∀ j, hessianRow12 j * scaledInverseRow12 j =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) := by
  intro j
  fin_cases j
  exact certificate_hessian_mul_scaledInverse_row_12_col_0
  exact certificate_hessian_mul_scaledInverse_row_12_col_1
  exact certificate_hessian_mul_scaledInverse_row_12_col_2
  exact certificate_hessian_mul_scaledInverse_row_12_col_3
  exact certificate_hessian_mul_scaledInverse_row_12_col_4
  exact certificate_hessian_mul_scaledInverse_row_12_col_5
  exact certificate_hessian_mul_scaledInverse_row_12_col_6
  exact certificate_hessian_mul_scaledInverse_row_12_col_7
  exact certificate_hessian_mul_scaledInverse_row_12_col_8
  exact certificate_hessian_mul_scaledInverse_row_12_col_9
  exact certificate_hessian_mul_scaledInverse_row_12_col_10
  exact certificate_hessian_mul_scaledInverse_row_12_col_11
  exact certificate_hessian_mul_scaledInverse_row_12_col_12
  exact certificate_hessian_mul_scaledInverse_row_12_col_13
  exact certificate_hessian_mul_scaledInverse_row_12_col_14

end RHClose.HomShellData167
