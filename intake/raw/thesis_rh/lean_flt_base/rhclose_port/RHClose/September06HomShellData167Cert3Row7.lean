/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row7
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_basis_factorization_row_7_col_0 :
    latticeNormRow7 (0 : ClassIndex) • hessianRow7 (0 : ClassIndex) =
      (2 : ℤ) • (homBasisRow7 (0 : ClassIndex) * normDiagonal * (homBasisRow7 (0 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_7_col_1 :
    latticeNormRow7 (1 : ClassIndex) • hessianRow7 (1 : ClassIndex) =
      (2 : ℤ) • (homBasisRow7 (1 : ClassIndex) * normDiagonal * (homBasisRow7 (1 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_7_col_2 :
    latticeNormRow7 (2 : ClassIndex) • hessianRow7 (2 : ClassIndex) =
      (2 : ℤ) • (homBasisRow7 (2 : ClassIndex) * normDiagonal * (homBasisRow7 (2 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_7_col_3 :
    latticeNormRow7 (3 : ClassIndex) • hessianRow7 (3 : ClassIndex) =
      (2 : ℤ) • (homBasisRow7 (3 : ClassIndex) * normDiagonal * (homBasisRow7 (3 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_7_col_4 :
    latticeNormRow7 (4 : ClassIndex) • hessianRow7 (4 : ClassIndex) =
      (2 : ℤ) • (homBasisRow7 (4 : ClassIndex) * normDiagonal * (homBasisRow7 (4 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_7_col_5 :
    latticeNormRow7 (5 : ClassIndex) • hessianRow7 (5 : ClassIndex) =
      (2 : ℤ) • (homBasisRow7 (5 : ClassIndex) * normDiagonal * (homBasisRow7 (5 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_7_col_6 :
    latticeNormRow7 (6 : ClassIndex) • hessianRow7 (6 : ClassIndex) =
      (2 : ℤ) • (homBasisRow7 (6 : ClassIndex) * normDiagonal * (homBasisRow7 (6 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_7_col_7 :
    latticeNormRow7 (7 : ClassIndex) • hessianRow7 (7 : ClassIndex) =
      (2 : ℤ) • (homBasisRow7 (7 : ClassIndex) * normDiagonal * (homBasisRow7 (7 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_7_col_8 :
    latticeNormRow7 (8 : ClassIndex) • hessianRow7 (8 : ClassIndex) =
      (2 : ℤ) • (homBasisRow7 (8 : ClassIndex) * normDiagonal * (homBasisRow7 (8 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_7_col_9 :
    latticeNormRow7 (9 : ClassIndex) • hessianRow7 (9 : ClassIndex) =
      (2 : ℤ) • (homBasisRow7 (9 : ClassIndex) * normDiagonal * (homBasisRow7 (9 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_7_col_10 :
    latticeNormRow7 (10 : ClassIndex) • hessianRow7 (10 : ClassIndex) =
      (2 : ℤ) • (homBasisRow7 (10 : ClassIndex) * normDiagonal * (homBasisRow7 (10 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_7_col_11 :
    latticeNormRow7 (11 : ClassIndex) • hessianRow7 (11 : ClassIndex) =
      (2 : ℤ) • (homBasisRow7 (11 : ClassIndex) * normDiagonal * (homBasisRow7 (11 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_7_col_12 :
    latticeNormRow7 (12 : ClassIndex) • hessianRow7 (12 : ClassIndex) =
      (2 : ℤ) • (homBasisRow7 (12 : ClassIndex) * normDiagonal * (homBasisRow7 (12 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_7_col_13 :
    latticeNormRow7 (13 : ClassIndex) • hessianRow7 (13 : ClassIndex) =
      (2 : ℤ) • (homBasisRow7 (13 : ClassIndex) * normDiagonal * (homBasisRow7 (13 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_7_col_14 :
    latticeNormRow7 (14 : ClassIndex) • hessianRow7 (14 : ClassIndex) =
      (2 : ℤ) • (homBasisRow7 (14 : ClassIndex) * normDiagonal * (homBasisRow7 (14 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_7 :
    ∀ j, latticeNormRow7 j • hessianRow7 j =
      (2 : ℤ) • (homBasisRow7 j * normDiagonal * (homBasisRow7 j)ᵀ) := by
  intro j
  fin_cases j
  exact certificate_hessian_basis_factorization_row_7_col_0
  exact certificate_hessian_basis_factorization_row_7_col_1
  exact certificate_hessian_basis_factorization_row_7_col_2
  exact certificate_hessian_basis_factorization_row_7_col_3
  exact certificate_hessian_basis_factorization_row_7_col_4
  exact certificate_hessian_basis_factorization_row_7_col_5
  exact certificate_hessian_basis_factorization_row_7_col_6
  exact certificate_hessian_basis_factorization_row_7_col_7
  exact certificate_hessian_basis_factorization_row_7_col_8
  exact certificate_hessian_basis_factorization_row_7_col_9
  exact certificate_hessian_basis_factorization_row_7_col_10
  exact certificate_hessian_basis_factorization_row_7_col_11
  exact certificate_hessian_basis_factorization_row_7_col_12
  exact certificate_hessian_basis_factorization_row_7_col_13
  exact certificate_hessian_basis_factorization_row_7_col_14

end RHClose.HomShellData167
