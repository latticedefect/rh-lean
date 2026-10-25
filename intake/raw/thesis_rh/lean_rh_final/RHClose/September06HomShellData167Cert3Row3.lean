/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row3
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_basis_factorization_row_3_col_0 :
    latticeNormRow3 (0 : ClassIndex) • hessianRow3 (0 : ClassIndex) =
      (2 : ℤ) • (homBasisRow3 (0 : ClassIndex) * normDiagonal * (homBasisRow3 (0 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_3_col_1 :
    latticeNormRow3 (1 : ClassIndex) • hessianRow3 (1 : ClassIndex) =
      (2 : ℤ) • (homBasisRow3 (1 : ClassIndex) * normDiagonal * (homBasisRow3 (1 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_3_col_2 :
    latticeNormRow3 (2 : ClassIndex) • hessianRow3 (2 : ClassIndex) =
      (2 : ℤ) • (homBasisRow3 (2 : ClassIndex) * normDiagonal * (homBasisRow3 (2 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_3_col_3 :
    latticeNormRow3 (3 : ClassIndex) • hessianRow3 (3 : ClassIndex) =
      (2 : ℤ) • (homBasisRow3 (3 : ClassIndex) * normDiagonal * (homBasisRow3 (3 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_3_col_4 :
    latticeNormRow3 (4 : ClassIndex) • hessianRow3 (4 : ClassIndex) =
      (2 : ℤ) • (homBasisRow3 (4 : ClassIndex) * normDiagonal * (homBasisRow3 (4 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_3_col_5 :
    latticeNormRow3 (5 : ClassIndex) • hessianRow3 (5 : ClassIndex) =
      (2 : ℤ) • (homBasisRow3 (5 : ClassIndex) * normDiagonal * (homBasisRow3 (5 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_3_col_6 :
    latticeNormRow3 (6 : ClassIndex) • hessianRow3 (6 : ClassIndex) =
      (2 : ℤ) • (homBasisRow3 (6 : ClassIndex) * normDiagonal * (homBasisRow3 (6 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_3_col_7 :
    latticeNormRow3 (7 : ClassIndex) • hessianRow3 (7 : ClassIndex) =
      (2 : ℤ) • (homBasisRow3 (7 : ClassIndex) * normDiagonal * (homBasisRow3 (7 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_3_col_8 :
    latticeNormRow3 (8 : ClassIndex) • hessianRow3 (8 : ClassIndex) =
      (2 : ℤ) • (homBasisRow3 (8 : ClassIndex) * normDiagonal * (homBasisRow3 (8 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_3_col_9 :
    latticeNormRow3 (9 : ClassIndex) • hessianRow3 (9 : ClassIndex) =
      (2 : ℤ) • (homBasisRow3 (9 : ClassIndex) * normDiagonal * (homBasisRow3 (9 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_3_col_10 :
    latticeNormRow3 (10 : ClassIndex) • hessianRow3 (10 : ClassIndex) =
      (2 : ℤ) • (homBasisRow3 (10 : ClassIndex) * normDiagonal * (homBasisRow3 (10 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_3_col_11 :
    latticeNormRow3 (11 : ClassIndex) • hessianRow3 (11 : ClassIndex) =
      (2 : ℤ) • (homBasisRow3 (11 : ClassIndex) * normDiagonal * (homBasisRow3 (11 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_3_col_12 :
    latticeNormRow3 (12 : ClassIndex) • hessianRow3 (12 : ClassIndex) =
      (2 : ℤ) • (homBasisRow3 (12 : ClassIndex) * normDiagonal * (homBasisRow3 (12 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_3_col_13 :
    latticeNormRow3 (13 : ClassIndex) • hessianRow3 (13 : ClassIndex) =
      (2 : ℤ) • (homBasisRow3 (13 : ClassIndex) * normDiagonal * (homBasisRow3 (13 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_3_col_14 :
    latticeNormRow3 (14 : ClassIndex) • hessianRow3 (14 : ClassIndex) =
      (2 : ℤ) • (homBasisRow3 (14 : ClassIndex) * normDiagonal * (homBasisRow3 (14 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_3 :
    ∀ j, latticeNormRow3 j • hessianRow3 j =
      (2 : ℤ) • (homBasisRow3 j * normDiagonal * (homBasisRow3 j)ᵀ) := by
  intro j
  fin_cases j
  exact certificate_hessian_basis_factorization_row_3_col_0
  exact certificate_hessian_basis_factorization_row_3_col_1
  exact certificate_hessian_basis_factorization_row_3_col_2
  exact certificate_hessian_basis_factorization_row_3_col_3
  exact certificate_hessian_basis_factorization_row_3_col_4
  exact certificate_hessian_basis_factorization_row_3_col_5
  exact certificate_hessian_basis_factorization_row_3_col_6
  exact certificate_hessian_basis_factorization_row_3_col_7
  exact certificate_hessian_basis_factorization_row_3_col_8
  exact certificate_hessian_basis_factorization_row_3_col_9
  exact certificate_hessian_basis_factorization_row_3_col_10
  exact certificate_hessian_basis_factorization_row_3_col_11
  exact certificate_hessian_basis_factorization_row_3_col_12
  exact certificate_hessian_basis_factorization_row_3_col_13
  exact certificate_hessian_basis_factorization_row_3_col_14

end RHClose.HomShellData167
