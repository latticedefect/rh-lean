/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row2
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_basis_factorization_row_2_col_0 :
    latticeNormRow2 (0 : ClassIndex) • hessianRow2 (0 : ClassIndex) =
      (2 : ℤ) • (homBasisRow2 (0 : ClassIndex) * normDiagonal * (homBasisRow2 (0 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_2_col_1 :
    latticeNormRow2 (1 : ClassIndex) • hessianRow2 (1 : ClassIndex) =
      (2 : ℤ) • (homBasisRow2 (1 : ClassIndex) * normDiagonal * (homBasisRow2 (1 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_2_col_2 :
    latticeNormRow2 (2 : ClassIndex) • hessianRow2 (2 : ClassIndex) =
      (2 : ℤ) • (homBasisRow2 (2 : ClassIndex) * normDiagonal * (homBasisRow2 (2 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_2_col_3 :
    latticeNormRow2 (3 : ClassIndex) • hessianRow2 (3 : ClassIndex) =
      (2 : ℤ) • (homBasisRow2 (3 : ClassIndex) * normDiagonal * (homBasisRow2 (3 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_2_col_4 :
    latticeNormRow2 (4 : ClassIndex) • hessianRow2 (4 : ClassIndex) =
      (2 : ℤ) • (homBasisRow2 (4 : ClassIndex) * normDiagonal * (homBasisRow2 (4 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_2_col_5 :
    latticeNormRow2 (5 : ClassIndex) • hessianRow2 (5 : ClassIndex) =
      (2 : ℤ) • (homBasisRow2 (5 : ClassIndex) * normDiagonal * (homBasisRow2 (5 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_2_col_6 :
    latticeNormRow2 (6 : ClassIndex) • hessianRow2 (6 : ClassIndex) =
      (2 : ℤ) • (homBasisRow2 (6 : ClassIndex) * normDiagonal * (homBasisRow2 (6 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_2_col_7 :
    latticeNormRow2 (7 : ClassIndex) • hessianRow2 (7 : ClassIndex) =
      (2 : ℤ) • (homBasisRow2 (7 : ClassIndex) * normDiagonal * (homBasisRow2 (7 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_2_col_8 :
    latticeNormRow2 (8 : ClassIndex) • hessianRow2 (8 : ClassIndex) =
      (2 : ℤ) • (homBasisRow2 (8 : ClassIndex) * normDiagonal * (homBasisRow2 (8 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_2_col_9 :
    latticeNormRow2 (9 : ClassIndex) • hessianRow2 (9 : ClassIndex) =
      (2 : ℤ) • (homBasisRow2 (9 : ClassIndex) * normDiagonal * (homBasisRow2 (9 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_2_col_10 :
    latticeNormRow2 (10 : ClassIndex) • hessianRow2 (10 : ClassIndex) =
      (2 : ℤ) • (homBasisRow2 (10 : ClassIndex) * normDiagonal * (homBasisRow2 (10 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_2_col_11 :
    latticeNormRow2 (11 : ClassIndex) • hessianRow2 (11 : ClassIndex) =
      (2 : ℤ) • (homBasisRow2 (11 : ClassIndex) * normDiagonal * (homBasisRow2 (11 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_2_col_12 :
    latticeNormRow2 (12 : ClassIndex) • hessianRow2 (12 : ClassIndex) =
      (2 : ℤ) • (homBasisRow2 (12 : ClassIndex) * normDiagonal * (homBasisRow2 (12 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_2_col_13 :
    latticeNormRow2 (13 : ClassIndex) • hessianRow2 (13 : ClassIndex) =
      (2 : ℤ) • (homBasisRow2 (13 : ClassIndex) * normDiagonal * (homBasisRow2 (13 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_2_col_14 :
    latticeNormRow2 (14 : ClassIndex) • hessianRow2 (14 : ClassIndex) =
      (2 : ℤ) • (homBasisRow2 (14 : ClassIndex) * normDiagonal * (homBasisRow2 (14 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_2 :
    ∀ j, latticeNormRow2 j • hessianRow2 j =
      (2 : ℤ) • (homBasisRow2 j * normDiagonal * (homBasisRow2 j)ᵀ) := by
  intro j
  fin_cases j
  exact certificate_hessian_basis_factorization_row_2_col_0
  exact certificate_hessian_basis_factorization_row_2_col_1
  exact certificate_hessian_basis_factorization_row_2_col_2
  exact certificate_hessian_basis_factorization_row_2_col_3
  exact certificate_hessian_basis_factorization_row_2_col_4
  exact certificate_hessian_basis_factorization_row_2_col_5
  exact certificate_hessian_basis_factorization_row_2_col_6
  exact certificate_hessian_basis_factorization_row_2_col_7
  exact certificate_hessian_basis_factorization_row_2_col_8
  exact certificate_hessian_basis_factorization_row_2_col_9
  exact certificate_hessian_basis_factorization_row_2_col_10
  exact certificate_hessian_basis_factorization_row_2_col_11
  exact certificate_hessian_basis_factorization_row_2_col_12
  exact certificate_hessian_basis_factorization_row_2_col_13
  exact certificate_hessian_basis_factorization_row_2_col_14

end RHClose.HomShellData167
