/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row6
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_mul_scaledInverse_row_6_col_0 :
    hessianRow6 (0 : ClassIndex) * scaledInverseRow6 (0 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_6_col_1 :
    hessianRow6 (1 : ClassIndex) * scaledInverseRow6 (1 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_6_col_2 :
    hessianRow6 (2 : ClassIndex) * scaledInverseRow6 (2 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_6_col_3 :
    hessianRow6 (3 : ClassIndex) * scaledInverseRow6 (3 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_6_col_4 :
    hessianRow6 (4 : ClassIndex) * scaledInverseRow6 (4 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_6_col_5 :
    hessianRow6 (5 : ClassIndex) * scaledInverseRow6 (5 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_6_col_6 :
    hessianRow6 (6 : ClassIndex) * scaledInverseRow6 (6 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_6_col_7 :
    hessianRow6 (7 : ClassIndex) * scaledInverseRow6 (7 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_6_col_8 :
    hessianRow6 (8 : ClassIndex) * scaledInverseRow6 (8 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_6_col_9 :
    hessianRow6 (9 : ClassIndex) * scaledInverseRow6 (9 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_6_col_10 :
    hessianRow6 (10 : ClassIndex) * scaledInverseRow6 (10 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_6_col_11 :
    hessianRow6 (11 : ClassIndex) * scaledInverseRow6 (11 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_6_col_12 :
    hessianRow6 (12 : ClassIndex) * scaledInverseRow6 (12 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_6_col_13 :
    hessianRow6 (13 : ClassIndex) * scaledInverseRow6 (13 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_6_col_14 :
    hessianRow6 (14 : ClassIndex) * scaledInverseRow6 (14 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_6 :
    ∀ j, hessianRow6 j * scaledInverseRow6 j =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) := by
  intro j
  fin_cases j
  exact certificate_hessian_mul_scaledInverse_row_6_col_0
  exact certificate_hessian_mul_scaledInverse_row_6_col_1
  exact certificate_hessian_mul_scaledInverse_row_6_col_2
  exact certificate_hessian_mul_scaledInverse_row_6_col_3
  exact certificate_hessian_mul_scaledInverse_row_6_col_4
  exact certificate_hessian_mul_scaledInverse_row_6_col_5
  exact certificate_hessian_mul_scaledInverse_row_6_col_6
  exact certificate_hessian_mul_scaledInverse_row_6_col_7
  exact certificate_hessian_mul_scaledInverse_row_6_col_8
  exact certificate_hessian_mul_scaledInverse_row_6_col_9
  exact certificate_hessian_mul_scaledInverse_row_6_col_10
  exact certificate_hessian_mul_scaledInverse_row_6_col_11
  exact certificate_hessian_mul_scaledInverse_row_6_col_12
  exact certificate_hessian_mul_scaledInverse_row_6_col_13
  exact certificate_hessian_mul_scaledInverse_row_6_col_14

end RHClose.HomShellData167
