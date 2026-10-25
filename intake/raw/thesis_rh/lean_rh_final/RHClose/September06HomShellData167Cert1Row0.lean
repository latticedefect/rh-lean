/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row0
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_mul_scaledInverse_row_0_col_0 :
    hessianRow0 (0 : ClassIndex) * scaledInverseRow0 (0 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_0_col_1 :
    hessianRow0 (1 : ClassIndex) * scaledInverseRow0 (1 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_0_col_2 :
    hessianRow0 (2 : ClassIndex) * scaledInverseRow0 (2 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_0_col_3 :
    hessianRow0 (3 : ClassIndex) * scaledInverseRow0 (3 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_0_col_4 :
    hessianRow0 (4 : ClassIndex) * scaledInverseRow0 (4 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_0_col_5 :
    hessianRow0 (5 : ClassIndex) * scaledInverseRow0 (5 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_0_col_6 :
    hessianRow0 (6 : ClassIndex) * scaledInverseRow0 (6 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_0_col_7 :
    hessianRow0 (7 : ClassIndex) * scaledInverseRow0 (7 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_0_col_8 :
    hessianRow0 (8 : ClassIndex) * scaledInverseRow0 (8 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_0_col_9 :
    hessianRow0 (9 : ClassIndex) * scaledInverseRow0 (9 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_0_col_10 :
    hessianRow0 (10 : ClassIndex) * scaledInverseRow0 (10 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_0_col_11 :
    hessianRow0 (11 : ClassIndex) * scaledInverseRow0 (11 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_0_col_12 :
    hessianRow0 (12 : ClassIndex) * scaledInverseRow0 (12 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_0_col_13 :
    hessianRow0 (13 : ClassIndex) * scaledInverseRow0 (13 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_0_col_14 :
    hessianRow0 (14 : ClassIndex) * scaledInverseRow0 (14 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_0 :
    ∀ j, hessianRow0 j * scaledInverseRow0 j =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) := by
  intro j
  fin_cases j
  exact certificate_hessian_mul_scaledInverse_row_0_col_0
  exact certificate_hessian_mul_scaledInverse_row_0_col_1
  exact certificate_hessian_mul_scaledInverse_row_0_col_2
  exact certificate_hessian_mul_scaledInverse_row_0_col_3
  exact certificate_hessian_mul_scaledInverse_row_0_col_4
  exact certificate_hessian_mul_scaledInverse_row_0_col_5
  exact certificate_hessian_mul_scaledInverse_row_0_col_6
  exact certificate_hessian_mul_scaledInverse_row_0_col_7
  exact certificate_hessian_mul_scaledInverse_row_0_col_8
  exact certificate_hessian_mul_scaledInverse_row_0_col_9
  exact certificate_hessian_mul_scaledInverse_row_0_col_10
  exact certificate_hessian_mul_scaledInverse_row_0_col_11
  exact certificate_hessian_mul_scaledInverse_row_0_col_12
  exact certificate_hessian_mul_scaledInverse_row_0_col_13
  exact certificate_hessian_mul_scaledInverse_row_0_col_14

end RHClose.HomShellData167
