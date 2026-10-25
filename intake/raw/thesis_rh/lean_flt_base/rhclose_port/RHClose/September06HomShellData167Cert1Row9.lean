/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row9
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_mul_scaledInverse_row_9_col_0 :
    hessianRow9 (0 : ClassIndex) * scaledInverseRow9 (0 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_9_col_1 :
    hessianRow9 (1 : ClassIndex) * scaledInverseRow9 (1 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_9_col_2 :
    hessianRow9 (2 : ClassIndex) * scaledInverseRow9 (2 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_9_col_3 :
    hessianRow9 (3 : ClassIndex) * scaledInverseRow9 (3 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_9_col_4 :
    hessianRow9 (4 : ClassIndex) * scaledInverseRow9 (4 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_9_col_5 :
    hessianRow9 (5 : ClassIndex) * scaledInverseRow9 (5 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_9_col_6 :
    hessianRow9 (6 : ClassIndex) * scaledInverseRow9 (6 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_9_col_7 :
    hessianRow9 (7 : ClassIndex) * scaledInverseRow9 (7 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_9_col_8 :
    hessianRow9 (8 : ClassIndex) * scaledInverseRow9 (8 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_9_col_9 :
    hessianRow9 (9 : ClassIndex) * scaledInverseRow9 (9 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_9_col_10 :
    hessianRow9 (10 : ClassIndex) * scaledInverseRow9 (10 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_9_col_11 :
    hessianRow9 (11 : ClassIndex) * scaledInverseRow9 (11 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_9_col_12 :
    hessianRow9 (12 : ClassIndex) * scaledInverseRow9 (12 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_9_col_13 :
    hessianRow9 (13 : ClassIndex) * scaledInverseRow9 (13 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_9_col_14 :
    hessianRow9 (14 : ClassIndex) * scaledInverseRow9 (14 : ClassIndex) =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_mul_scaledInverse_row_9 :
    ∀ j, hessianRow9 j * scaledInverseRow9 j =
      (167 : ℤ) • (1 : Matrix Coordinate Coordinate ℤ) := by
  intro j
  fin_cases j
  exact certificate_hessian_mul_scaledInverse_row_9_col_0
  exact certificate_hessian_mul_scaledInverse_row_9_col_1
  exact certificate_hessian_mul_scaledInverse_row_9_col_2
  exact certificate_hessian_mul_scaledInverse_row_9_col_3
  exact certificate_hessian_mul_scaledInverse_row_9_col_4
  exact certificate_hessian_mul_scaledInverse_row_9_col_5
  exact certificate_hessian_mul_scaledInverse_row_9_col_6
  exact certificate_hessian_mul_scaledInverse_row_9_col_7
  exact certificate_hessian_mul_scaledInverse_row_9_col_8
  exact certificate_hessian_mul_scaledInverse_row_9_col_9
  exact certificate_hessian_mul_scaledInverse_row_9_col_10
  exact certificate_hessian_mul_scaledInverse_row_9_col_11
  exact certificate_hessian_mul_scaledInverse_row_9_col_12
  exact certificate_hessian_mul_scaledInverse_row_9_col_13
  exact certificate_hessian_mul_scaledInverse_row_9_col_14

end RHClose.HomShellData167
