/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row10
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_mul_scaledInverse_row_10_col_0 :
    hessianRow10 (0 : ClassIndex) * scaledInverseRow10 (0 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_10_col_1 :
    hessianRow10 (1 : ClassIndex) * scaledInverseRow10 (1 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_10_col_2 :
    hessianRow10 (2 : ClassIndex) * scaledInverseRow10 (2 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_10_col_3 :
    hessianRow10 (3 : ClassIndex) * scaledInverseRow10 (3 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_10_col_4 :
    hessianRow10 (4 : ClassIndex) * scaledInverseRow10 (4 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_10_col_5 :
    hessianRow10 (5 : ClassIndex) * scaledInverseRow10 (5 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_10_col_6 :
    hessianRow10 (6 : ClassIndex) * scaledInverseRow10 (6 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_10_col_7 :
    hessianRow10 (7 : ClassIndex) * scaledInverseRow10 (7 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_10_col_8 :
    hessianRow10 (8 : ClassIndex) * scaledInverseRow10 (8 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_10_col_9 :
    hessianRow10 (9 : ClassIndex) * scaledInverseRow10 (9 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_10_col_10 :
    hessianRow10 (10 : ClassIndex) * scaledInverseRow10 (10 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_10_col_11 :
    hessianRow10 (11 : ClassIndex) * scaledInverseRow10 (11 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_10_col_12 :
    hessianRow10 (12 : ClassIndex) * scaledInverseRow10 (12 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_10_col_13 :
    hessianRow10 (13 : ClassIndex) * scaledInverseRow10 (13 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_10_col_14 :
    hessianRow10 (14 : ClassIndex) * scaledInverseRow10 (14 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_10 :
    ∀ j, hessianRow10 j * scaledInverseRow10 j =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) := by
  intro j
  fin_cases j
  exact certificate_hessian_mul_scaledInverse_row_10_col_0
  exact certificate_hessian_mul_scaledInverse_row_10_col_1
  exact certificate_hessian_mul_scaledInverse_row_10_col_2
  exact certificate_hessian_mul_scaledInverse_row_10_col_3
  exact certificate_hessian_mul_scaledInverse_row_10_col_4
  exact certificate_hessian_mul_scaledInverse_row_10_col_5
  exact certificate_hessian_mul_scaledInverse_row_10_col_6
  exact certificate_hessian_mul_scaledInverse_row_10_col_7
  exact certificate_hessian_mul_scaledInverse_row_10_col_8
  exact certificate_hessian_mul_scaledInverse_row_10_col_9
  exact certificate_hessian_mul_scaledInverse_row_10_col_10
  exact certificate_hessian_mul_scaledInverse_row_10_col_11
  exact certificate_hessian_mul_scaledInverse_row_10_col_12
  exact certificate_hessian_mul_scaledInverse_row_10_col_13
  exact certificate_hessian_mul_scaledInverse_row_10_col_14

end RHClose.HomShellData167
