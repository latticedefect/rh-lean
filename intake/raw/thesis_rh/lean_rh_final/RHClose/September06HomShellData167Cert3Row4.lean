/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row4
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_basis_factorization_row_4_col_0 :
    latticeNormRow4 (0 : ClassIndex) • hessianRow4 (0 : ClassIndex) =
      (2 : ℤ) • (homBasisRow4 (0 : ClassIndex) * normDiagonal * (homBasisRow4 (0 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_4_col_1 :
    latticeNormRow4 (1 : ClassIndex) • hessianRow4 (1 : ClassIndex) =
      (2 : ℤ) • (homBasisRow4 (1 : ClassIndex) * normDiagonal * (homBasisRow4 (1 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_4_col_2 :
    latticeNormRow4 (2 : ClassIndex) • hessianRow4 (2 : ClassIndex) =
      (2 : ℤ) • (homBasisRow4 (2 : ClassIndex) * normDiagonal * (homBasisRow4 (2 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_4_col_3 :
    latticeNormRow4 (3 : ClassIndex) • hessianRow4 (3 : ClassIndex) =
      (2 : ℤ) • (homBasisRow4 (3 : ClassIndex) * normDiagonal * (homBasisRow4 (3 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_4_col_4 :
    latticeNormRow4 (4 : ClassIndex) • hessianRow4 (4 : ClassIndex) =
      (2 : ℤ) • (homBasisRow4 (4 : ClassIndex) * normDiagonal * (homBasisRow4 (4 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_4_col_5 :
    latticeNormRow4 (5 : ClassIndex) • hessianRow4 (5 : ClassIndex) =
      (2 : ℤ) • (homBasisRow4 (5 : ClassIndex) * normDiagonal * (homBasisRow4 (5 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_4_col_6 :
    latticeNormRow4 (6 : ClassIndex) • hessianRow4 (6 : ClassIndex) =
      (2 : ℤ) • (homBasisRow4 (6 : ClassIndex) * normDiagonal * (homBasisRow4 (6 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_4_col_7 :
    latticeNormRow4 (7 : ClassIndex) • hessianRow4 (7 : ClassIndex) =
      (2 : ℤ) • (homBasisRow4 (7 : ClassIndex) * normDiagonal * (homBasisRow4 (7 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_4_col_8 :
    latticeNormRow4 (8 : ClassIndex) • hessianRow4 (8 : ClassIndex) =
      (2 : ℤ) • (homBasisRow4 (8 : ClassIndex) * normDiagonal * (homBasisRow4 (8 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_4_col_9 :
    latticeNormRow4 (9 : ClassIndex) • hessianRow4 (9 : ClassIndex) =
      (2 : ℤ) • (homBasisRow4 (9 : ClassIndex) * normDiagonal * (homBasisRow4 (9 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_4_col_10 :
    latticeNormRow4 (10 : ClassIndex) • hessianRow4 (10 : ClassIndex) =
      (2 : ℤ) • (homBasisRow4 (10 : ClassIndex) * normDiagonal * (homBasisRow4 (10 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_4_col_11 :
    latticeNormRow4 (11 : ClassIndex) • hessianRow4 (11 : ClassIndex) =
      (2 : ℤ) • (homBasisRow4 (11 : ClassIndex) * normDiagonal * (homBasisRow4 (11 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_4_col_12 :
    latticeNormRow4 (12 : ClassIndex) • hessianRow4 (12 : ClassIndex) =
      (2 : ℤ) • (homBasisRow4 (12 : ClassIndex) * normDiagonal * (homBasisRow4 (12 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_4_col_13 :
    latticeNormRow4 (13 : ClassIndex) • hessianRow4 (13 : ClassIndex) =
      (2 : ℤ) • (homBasisRow4 (13 : ClassIndex) * normDiagonal * (homBasisRow4 (13 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_4_col_14 :
    latticeNormRow4 (14 : ClassIndex) • hessianRow4 (14 : ClassIndex) =
      (2 : ℤ) • (homBasisRow4 (14 : ClassIndex) * normDiagonal * (homBasisRow4 (14 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_4 :
    ∀ j, latticeNormRow4 j • hessianRow4 j =
      (2 : ℤ) • (homBasisRow4 j * normDiagonal * (homBasisRow4 j)ᵀ) := by
  intro j
  fin_cases j
  exact certificate_hessian_basis_factorization_row_4_col_0
  exact certificate_hessian_basis_factorization_row_4_col_1
  exact certificate_hessian_basis_factorization_row_4_col_2
  exact certificate_hessian_basis_factorization_row_4_col_3
  exact certificate_hessian_basis_factorization_row_4_col_4
  exact certificate_hessian_basis_factorization_row_4_col_5
  exact certificate_hessian_basis_factorization_row_4_col_6
  exact certificate_hessian_basis_factorization_row_4_col_7
  exact certificate_hessian_basis_factorization_row_4_col_8
  exact certificate_hessian_basis_factorization_row_4_col_9
  exact certificate_hessian_basis_factorization_row_4_col_10
  exact certificate_hessian_basis_factorization_row_4_col_11
  exact certificate_hessian_basis_factorization_row_4_col_12
  exact certificate_hessian_basis_factorization_row_4_col_13
  exact certificate_hessian_basis_factorization_row_4_col_14

end RHClose.HomShellData167
