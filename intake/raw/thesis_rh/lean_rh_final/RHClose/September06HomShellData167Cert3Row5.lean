/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row5
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_basis_factorization_row_5_col_0 :
    latticeNormRow5 (0 : ClassIndex) • hessianRow5 (0 : ClassIndex) =
      (2 : ℤ) • (homBasisRow5 (0 : ClassIndex) * normDiagonal * (homBasisRow5 (0 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_5_col_1 :
    latticeNormRow5 (1 : ClassIndex) • hessianRow5 (1 : ClassIndex) =
      (2 : ℤ) • (homBasisRow5 (1 : ClassIndex) * normDiagonal * (homBasisRow5 (1 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_5_col_2 :
    latticeNormRow5 (2 : ClassIndex) • hessianRow5 (2 : ClassIndex) =
      (2 : ℤ) • (homBasisRow5 (2 : ClassIndex) * normDiagonal * (homBasisRow5 (2 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_5_col_3 :
    latticeNormRow5 (3 : ClassIndex) • hessianRow5 (3 : ClassIndex) =
      (2 : ℤ) • (homBasisRow5 (3 : ClassIndex) * normDiagonal * (homBasisRow5 (3 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_5_col_4 :
    latticeNormRow5 (4 : ClassIndex) • hessianRow5 (4 : ClassIndex) =
      (2 : ℤ) • (homBasisRow5 (4 : ClassIndex) * normDiagonal * (homBasisRow5 (4 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_5_col_5 :
    latticeNormRow5 (5 : ClassIndex) • hessianRow5 (5 : ClassIndex) =
      (2 : ℤ) • (homBasisRow5 (5 : ClassIndex) * normDiagonal * (homBasisRow5 (5 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_5_col_6 :
    latticeNormRow5 (6 : ClassIndex) • hessianRow5 (6 : ClassIndex) =
      (2 : ℤ) • (homBasisRow5 (6 : ClassIndex) * normDiagonal * (homBasisRow5 (6 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_5_col_7 :
    latticeNormRow5 (7 : ClassIndex) • hessianRow5 (7 : ClassIndex) =
      (2 : ℤ) • (homBasisRow5 (7 : ClassIndex) * normDiagonal * (homBasisRow5 (7 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_5_col_8 :
    latticeNormRow5 (8 : ClassIndex) • hessianRow5 (8 : ClassIndex) =
      (2 : ℤ) • (homBasisRow5 (8 : ClassIndex) * normDiagonal * (homBasisRow5 (8 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_5_col_9 :
    latticeNormRow5 (9 : ClassIndex) • hessianRow5 (9 : ClassIndex) =
      (2 : ℤ) • (homBasisRow5 (9 : ClassIndex) * normDiagonal * (homBasisRow5 (9 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_5_col_10 :
    latticeNormRow5 (10 : ClassIndex) • hessianRow5 (10 : ClassIndex) =
      (2 : ℤ) • (homBasisRow5 (10 : ClassIndex) * normDiagonal * (homBasisRow5 (10 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_5_col_11 :
    latticeNormRow5 (11 : ClassIndex) • hessianRow5 (11 : ClassIndex) =
      (2 : ℤ) • (homBasisRow5 (11 : ClassIndex) * normDiagonal * (homBasisRow5 (11 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_5_col_12 :
    latticeNormRow5 (12 : ClassIndex) • hessianRow5 (12 : ClassIndex) =
      (2 : ℤ) • (homBasisRow5 (12 : ClassIndex) * normDiagonal * (homBasisRow5 (12 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_5_col_13 :
    latticeNormRow5 (13 : ClassIndex) • hessianRow5 (13 : ClassIndex) =
      (2 : ℤ) • (homBasisRow5 (13 : ClassIndex) * normDiagonal * (homBasisRow5 (13 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_5_col_14 :
    latticeNormRow5 (14 : ClassIndex) • hessianRow5 (14 : ClassIndex) =
      (2 : ℤ) • (homBasisRow5 (14 : ClassIndex) * normDiagonal * (homBasisRow5 (14 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_5 :
    ∀ j, latticeNormRow5 j • hessianRow5 j =
      (2 : ℤ) • (homBasisRow5 j * normDiagonal * (homBasisRow5 j)ᵀ) := by
  intro j
  fin_cases j
  exact certificate_hessian_basis_factorization_row_5_col_0
  exact certificate_hessian_basis_factorization_row_5_col_1
  exact certificate_hessian_basis_factorization_row_5_col_2
  exact certificate_hessian_basis_factorization_row_5_col_3
  exact certificate_hessian_basis_factorization_row_5_col_4
  exact certificate_hessian_basis_factorization_row_5_col_5
  exact certificate_hessian_basis_factorization_row_5_col_6
  exact certificate_hessian_basis_factorization_row_5_col_7
  exact certificate_hessian_basis_factorization_row_5_col_8
  exact certificate_hessian_basis_factorization_row_5_col_9
  exact certificate_hessian_basis_factorization_row_5_col_10
  exact certificate_hessian_basis_factorization_row_5_col_11
  exact certificate_hessian_basis_factorization_row_5_col_12
  exact certificate_hessian_basis_factorization_row_5_col_13
  exact certificate_hessian_basis_factorization_row_5_col_14

end RHClose.HomShellData167
