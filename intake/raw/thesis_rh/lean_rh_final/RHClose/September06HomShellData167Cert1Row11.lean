/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row11
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_mul_scaledInverse_row_11_col_0 :
    hessianRow11 (0 : ClassIndex) * scaledInverseRow11 (0 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_11_col_1 :
    hessianRow11 (1 : ClassIndex) * scaledInverseRow11 (1 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_11_col_2 :
    hessianRow11 (2 : ClassIndex) * scaledInverseRow11 (2 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_11_col_3 :
    hessianRow11 (3 : ClassIndex) * scaledInverseRow11 (3 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_11_col_4 :
    hessianRow11 (4 : ClassIndex) * scaledInverseRow11 (4 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_11_col_5 :
    hessianRow11 (5 : ClassIndex) * scaledInverseRow11 (5 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_11_col_6 :
    hessianRow11 (6 : ClassIndex) * scaledInverseRow11 (6 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_11_col_7 :
    hessianRow11 (7 : ClassIndex) * scaledInverseRow11 (7 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_11_col_8 :
    hessianRow11 (8 : ClassIndex) * scaledInverseRow11 (8 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_11_col_9 :
    hessianRow11 (9 : ClassIndex) * scaledInverseRow11 (9 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_11_col_10 :
    hessianRow11 (10 : ClassIndex) * scaledInverseRow11 (10 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_11_col_11 :
    hessianRow11 (11 : ClassIndex) * scaledInverseRow11 (11 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_11_col_12 :
    hessianRow11 (12 : ClassIndex) * scaledInverseRow11 (12 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_11_col_13 :
    hessianRow11 (13 : ClassIndex) * scaledInverseRow11 (13 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_11_col_14 :
    hessianRow11 (14 : ClassIndex) * scaledInverseRow11 (14 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_11 :
    ∀ j, hessianRow11 j * scaledInverseRow11 j =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) := by
  intro j
  fin_cases j
  exact certificate_hessian_mul_scaledInverse_row_11_col_0
  exact certificate_hessian_mul_scaledInverse_row_11_col_1
  exact certificate_hessian_mul_scaledInverse_row_11_col_2
  exact certificate_hessian_mul_scaledInverse_row_11_col_3
  exact certificate_hessian_mul_scaledInverse_row_11_col_4
  exact certificate_hessian_mul_scaledInverse_row_11_col_5
  exact certificate_hessian_mul_scaledInverse_row_11_col_6
  exact certificate_hessian_mul_scaledInverse_row_11_col_7
  exact certificate_hessian_mul_scaledInverse_row_11_col_8
  exact certificate_hessian_mul_scaledInverse_row_11_col_9
  exact certificate_hessian_mul_scaledInverse_row_11_col_10
  exact certificate_hessian_mul_scaledInverse_row_11_col_11
  exact certificate_hessian_mul_scaledInverse_row_11_col_12
  exact certificate_hessian_mul_scaledInverse_row_11_col_13
  exact certificate_hessian_mul_scaledInverse_row_11_col_14

end RHClose.HomShellData167
