/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row4
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_mul_scaledInverse_row_4_col_0 :
    hessianRow4 (0 : ClassIndex) * scaledInverseRow4 (0 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_4_col_1 :
    hessianRow4 (1 : ClassIndex) * scaledInverseRow4 (1 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_4_col_2 :
    hessianRow4 (2 : ClassIndex) * scaledInverseRow4 (2 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_4_col_3 :
    hessianRow4 (3 : ClassIndex) * scaledInverseRow4 (3 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_4_col_4 :
    hessianRow4 (4 : ClassIndex) * scaledInverseRow4 (4 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_4_col_5 :
    hessianRow4 (5 : ClassIndex) * scaledInverseRow4 (5 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_4_col_6 :
    hessianRow4 (6 : ClassIndex) * scaledInverseRow4 (6 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_4_col_7 :
    hessianRow4 (7 : ClassIndex) * scaledInverseRow4 (7 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_4_col_8 :
    hessianRow4 (8 : ClassIndex) * scaledInverseRow4 (8 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_4_col_9 :
    hessianRow4 (9 : ClassIndex) * scaledInverseRow4 (9 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_4_col_10 :
    hessianRow4 (10 : ClassIndex) * scaledInverseRow4 (10 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_4_col_11 :
    hessianRow4 (11 : ClassIndex) * scaledInverseRow4 (11 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_4_col_12 :
    hessianRow4 (12 : ClassIndex) * scaledInverseRow4 (12 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_4_col_13 :
    hessianRow4 (13 : ClassIndex) * scaledInverseRow4 (13 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_4_col_14 :
    hessianRow4 (14 : ClassIndex) * scaledInverseRow4 (14 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_4 :
    ∀ j, hessianRow4 j * scaledInverseRow4 j =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) := by
  intro j
  fin_cases j
  exact certificate_hessian_mul_scaledInverse_row_4_col_0
  exact certificate_hessian_mul_scaledInverse_row_4_col_1
  exact certificate_hessian_mul_scaledInverse_row_4_col_2
  exact certificate_hessian_mul_scaledInverse_row_4_col_3
  exact certificate_hessian_mul_scaledInverse_row_4_col_4
  exact certificate_hessian_mul_scaledInverse_row_4_col_5
  exact certificate_hessian_mul_scaledInverse_row_4_col_6
  exact certificate_hessian_mul_scaledInverse_row_4_col_7
  exact certificate_hessian_mul_scaledInverse_row_4_col_8
  exact certificate_hessian_mul_scaledInverse_row_4_col_9
  exact certificate_hessian_mul_scaledInverse_row_4_col_10
  exact certificate_hessian_mul_scaledInverse_row_4_col_11
  exact certificate_hessian_mul_scaledInverse_row_4_col_12
  exact certificate_hessian_mul_scaledInverse_row_4_col_13
  exact certificate_hessian_mul_scaledInverse_row_4_col_14

end RHClose.HomShellData167
