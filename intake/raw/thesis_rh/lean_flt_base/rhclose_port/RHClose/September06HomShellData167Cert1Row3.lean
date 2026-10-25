/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row3
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_mul_scaledInverse_row_3_col_0 :
    hessianRow3 (0 : ClassIndex) * scaledInverseRow3 (0 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_3_col_1 :
    hessianRow3 (1 : ClassIndex) * scaledInverseRow3 (1 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_3_col_2 :
    hessianRow3 (2 : ClassIndex) * scaledInverseRow3 (2 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_3_col_3 :
    hessianRow3 (3 : ClassIndex) * scaledInverseRow3 (3 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_3_col_4 :
    hessianRow3 (4 : ClassIndex) * scaledInverseRow3 (4 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_3_col_5 :
    hessianRow3 (5 : ClassIndex) * scaledInverseRow3 (5 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_3_col_6 :
    hessianRow3 (6 : ClassIndex) * scaledInverseRow3 (6 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_3_col_7 :
    hessianRow3 (7 : ClassIndex) * scaledInverseRow3 (7 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_3_col_8 :
    hessianRow3 (8 : ClassIndex) * scaledInverseRow3 (8 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_3_col_9 :
    hessianRow3 (9 : ClassIndex) * scaledInverseRow3 (9 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_3_col_10 :
    hessianRow3 (10 : ClassIndex) * scaledInverseRow3 (10 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_3_col_11 :
    hessianRow3 (11 : ClassIndex) * scaledInverseRow3 (11 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_3_col_12 :
    hessianRow3 (12 : ClassIndex) * scaledInverseRow3 (12 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_3_col_13 :
    hessianRow3 (13 : ClassIndex) * scaledInverseRow3 (13 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_3_col_14 :
    hessianRow3 (14 : ClassIndex) * scaledInverseRow3 (14 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_3 :
    ∀ j, hessianRow3 j * scaledInverseRow3 j =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) := by
  intro j
  fin_cases j
  exact certificate_hessian_mul_scaledInverse_row_3_col_0
  exact certificate_hessian_mul_scaledInverse_row_3_col_1
  exact certificate_hessian_mul_scaledInverse_row_3_col_2
  exact certificate_hessian_mul_scaledInverse_row_3_col_3
  exact certificate_hessian_mul_scaledInverse_row_3_col_4
  exact certificate_hessian_mul_scaledInverse_row_3_col_5
  exact certificate_hessian_mul_scaledInverse_row_3_col_6
  exact certificate_hessian_mul_scaledInverse_row_3_col_7
  exact certificate_hessian_mul_scaledInverse_row_3_col_8
  exact certificate_hessian_mul_scaledInverse_row_3_col_9
  exact certificate_hessian_mul_scaledInverse_row_3_col_10
  exact certificate_hessian_mul_scaledInverse_row_3_col_11
  exact certificate_hessian_mul_scaledInverse_row_3_col_12
  exact certificate_hessian_mul_scaledInverse_row_3_col_13
  exact certificate_hessian_mul_scaledInverse_row_3_col_14

end RHClose.HomShellData167
