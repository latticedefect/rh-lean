/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row14
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_basis_factorization_row_14_col_0 :
    latticeNormRow14 (0 : ClassIndex) • hessianRow14 (0 : ClassIndex) =
      (2 : ℤ) • (homBasisRow14 (0 : ClassIndex) * normDiagonal * (homBasisRow14 (0 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_14_col_1 :
    latticeNormRow14 (1 : ClassIndex) • hessianRow14 (1 : ClassIndex) =
      (2 : ℤ) • (homBasisRow14 (1 : ClassIndex) * normDiagonal * (homBasisRow14 (1 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_14_col_2 :
    latticeNormRow14 (2 : ClassIndex) • hessianRow14 (2 : ClassIndex) =
      (2 : ℤ) • (homBasisRow14 (2 : ClassIndex) * normDiagonal * (homBasisRow14 (2 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_14_col_3 :
    latticeNormRow14 (3 : ClassIndex) • hessianRow14 (3 : ClassIndex) =
      (2 : ℤ) • (homBasisRow14 (3 : ClassIndex) * normDiagonal * (homBasisRow14 (3 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_14_col_4 :
    latticeNormRow14 (4 : ClassIndex) • hessianRow14 (4 : ClassIndex) =
      (2 : ℤ) • (homBasisRow14 (4 : ClassIndex) * normDiagonal * (homBasisRow14 (4 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_14_col_5 :
    latticeNormRow14 (5 : ClassIndex) • hessianRow14 (5 : ClassIndex) =
      (2 : ℤ) • (homBasisRow14 (5 : ClassIndex) * normDiagonal * (homBasisRow14 (5 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_14_col_6 :
    latticeNormRow14 (6 : ClassIndex) • hessianRow14 (6 : ClassIndex) =
      (2 : ℤ) • (homBasisRow14 (6 : ClassIndex) * normDiagonal * (homBasisRow14 (6 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_14_col_7 :
    latticeNormRow14 (7 : ClassIndex) • hessianRow14 (7 : ClassIndex) =
      (2 : ℤ) • (homBasisRow14 (7 : ClassIndex) * normDiagonal * (homBasisRow14 (7 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_14_col_8 :
    latticeNormRow14 (8 : ClassIndex) • hessianRow14 (8 : ClassIndex) =
      (2 : ℤ) • (homBasisRow14 (8 : ClassIndex) * normDiagonal * (homBasisRow14 (8 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_14_col_9 :
    latticeNormRow14 (9 : ClassIndex) • hessianRow14 (9 : ClassIndex) =
      (2 : ℤ) • (homBasisRow14 (9 : ClassIndex) * normDiagonal * (homBasisRow14 (9 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_14_col_10 :
    latticeNormRow14 (10 : ClassIndex) • hessianRow14 (10 : ClassIndex) =
      (2 : ℤ) • (homBasisRow14 (10 : ClassIndex) * normDiagonal * (homBasisRow14 (10 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_14_col_11 :
    latticeNormRow14 (11 : ClassIndex) • hessianRow14 (11 : ClassIndex) =
      (2 : ℤ) • (homBasisRow14 (11 : ClassIndex) * normDiagonal * (homBasisRow14 (11 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_14_col_12 :
    latticeNormRow14 (12 : ClassIndex) • hessianRow14 (12 : ClassIndex) =
      (2 : ℤ) • (homBasisRow14 (12 : ClassIndex) * normDiagonal * (homBasisRow14 (12 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_14_col_13 :
    latticeNormRow14 (13 : ClassIndex) • hessianRow14 (13 : ClassIndex) =
      (2 : ℤ) • (homBasisRow14 (13 : ClassIndex) * normDiagonal * (homBasisRow14 (13 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_14_col_14 :
    latticeNormRow14 (14 : ClassIndex) • hessianRow14 (14 : ClassIndex) =
      (2 : ℤ) • (homBasisRow14 (14 : ClassIndex) * normDiagonal * (homBasisRow14 (14 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_14 :
    ∀ j, latticeNormRow14 j • hessianRow14 j =
      (2 : ℤ) • (homBasisRow14 j * normDiagonal * (homBasisRow14 j)ᵀ) := by
  intro j
  fin_cases j
  exact certificate_hessian_basis_factorization_row_14_col_0
  exact certificate_hessian_basis_factorization_row_14_col_1
  exact certificate_hessian_basis_factorization_row_14_col_2
  exact certificate_hessian_basis_factorization_row_14_col_3
  exact certificate_hessian_basis_factorization_row_14_col_4
  exact certificate_hessian_basis_factorization_row_14_col_5
  exact certificate_hessian_basis_factorization_row_14_col_6
  exact certificate_hessian_basis_factorization_row_14_col_7
  exact certificate_hessian_basis_factorization_row_14_col_8
  exact certificate_hessian_basis_factorization_row_14_col_9
  exact certificate_hessian_basis_factorization_row_14_col_10
  exact certificate_hessian_basis_factorization_row_14_col_11
  exact certificate_hessian_basis_factorization_row_14_col_12
  exact certificate_hessian_basis_factorization_row_14_col_13
  exact certificate_hessian_basis_factorization_row_14_col_14

end RHClose.HomShellData167
