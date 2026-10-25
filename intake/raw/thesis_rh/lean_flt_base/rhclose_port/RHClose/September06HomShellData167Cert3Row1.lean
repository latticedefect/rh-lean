/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row1
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_basis_factorization_row_1_col_0 :
    latticeNormRow1 (0 : ClassIndex) • hessianRow1 (0 : ClassIndex) =
      (2 : ℤ) • (homBasisRow1 (0 : ClassIndex) * normDiagonal * (homBasisRow1 (0 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_1_col_1 :
    latticeNormRow1 (1 : ClassIndex) • hessianRow1 (1 : ClassIndex) =
      (2 : ℤ) • (homBasisRow1 (1 : ClassIndex) * normDiagonal * (homBasisRow1 (1 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_1_col_2 :
    latticeNormRow1 (2 : ClassIndex) • hessianRow1 (2 : ClassIndex) =
      (2 : ℤ) • (homBasisRow1 (2 : ClassIndex) * normDiagonal * (homBasisRow1 (2 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_1_col_3 :
    latticeNormRow1 (3 : ClassIndex) • hessianRow1 (3 : ClassIndex) =
      (2 : ℤ) • (homBasisRow1 (3 : ClassIndex) * normDiagonal * (homBasisRow1 (3 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_1_col_4 :
    latticeNormRow1 (4 : ClassIndex) • hessianRow1 (4 : ClassIndex) =
      (2 : ℤ) • (homBasisRow1 (4 : ClassIndex) * normDiagonal * (homBasisRow1 (4 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_1_col_5 :
    latticeNormRow1 (5 : ClassIndex) • hessianRow1 (5 : ClassIndex) =
      (2 : ℤ) • (homBasisRow1 (5 : ClassIndex) * normDiagonal * (homBasisRow1 (5 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_1_col_6 :
    latticeNormRow1 (6 : ClassIndex) • hessianRow1 (6 : ClassIndex) =
      (2 : ℤ) • (homBasisRow1 (6 : ClassIndex) * normDiagonal * (homBasisRow1 (6 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_1_col_7 :
    latticeNormRow1 (7 : ClassIndex) • hessianRow1 (7 : ClassIndex) =
      (2 : ℤ) • (homBasisRow1 (7 : ClassIndex) * normDiagonal * (homBasisRow1 (7 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_1_col_8 :
    latticeNormRow1 (8 : ClassIndex) • hessianRow1 (8 : ClassIndex) =
      (2 : ℤ) • (homBasisRow1 (8 : ClassIndex) * normDiagonal * (homBasisRow1 (8 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_1_col_9 :
    latticeNormRow1 (9 : ClassIndex) • hessianRow1 (9 : ClassIndex) =
      (2 : ℤ) • (homBasisRow1 (9 : ClassIndex) * normDiagonal * (homBasisRow1 (9 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_1_col_10 :
    latticeNormRow1 (10 : ClassIndex) • hessianRow1 (10 : ClassIndex) =
      (2 : ℤ) • (homBasisRow1 (10 : ClassIndex) * normDiagonal * (homBasisRow1 (10 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_1_col_11 :
    latticeNormRow1 (11 : ClassIndex) • hessianRow1 (11 : ClassIndex) =
      (2 : ℤ) • (homBasisRow1 (11 : ClassIndex) * normDiagonal * (homBasisRow1 (11 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_1_col_12 :
    latticeNormRow1 (12 : ClassIndex) • hessianRow1 (12 : ClassIndex) =
      (2 : ℤ) • (homBasisRow1 (12 : ClassIndex) * normDiagonal * (homBasisRow1 (12 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_1_col_13 :
    latticeNormRow1 (13 : ClassIndex) • hessianRow1 (13 : ClassIndex) =
      (2 : ℤ) • (homBasisRow1 (13 : ClassIndex) * normDiagonal * (homBasisRow1 (13 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_1_col_14 :
    latticeNormRow1 (14 : ClassIndex) • hessianRow1 (14 : ClassIndex) =
      (2 : ℤ) • (homBasisRow1 (14 : ClassIndex) * normDiagonal * (homBasisRow1 (14 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_1 :
    ∀ j, latticeNormRow1 j • hessianRow1 j =
      (2 : ℤ) • (homBasisRow1 j * normDiagonal * (homBasisRow1 j)ᵀ) := by
  intro j
  fin_cases j
  exact certificate_hessian_basis_factorization_row_1_col_0
  exact certificate_hessian_basis_factorization_row_1_col_1
  exact certificate_hessian_basis_factorization_row_1_col_2
  exact certificate_hessian_basis_factorization_row_1_col_3
  exact certificate_hessian_basis_factorization_row_1_col_4
  exact certificate_hessian_basis_factorization_row_1_col_5
  exact certificate_hessian_basis_factorization_row_1_col_6
  exact certificate_hessian_basis_factorization_row_1_col_7
  exact certificate_hessian_basis_factorization_row_1_col_8
  exact certificate_hessian_basis_factorization_row_1_col_9
  exact certificate_hessian_basis_factorization_row_1_col_10
  exact certificate_hessian_basis_factorization_row_1_col_11
  exact certificate_hessian_basis_factorization_row_1_col_12
  exact certificate_hessian_basis_factorization_row_1_col_13
  exact certificate_hessian_basis_factorization_row_1_col_14

end RHClose.HomShellData167
