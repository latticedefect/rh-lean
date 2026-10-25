/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row8
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_basis_factorization_row_8_col_0 :
    latticeNormRow8 (0 : ClassIndex) • hessianRow8 (0 : ClassIndex) =
      (2 : ℤ) • (homBasisRow8 (0 : ClassIndex) * normDiagonal * (homBasisRow8 (0 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_8_col_1 :
    latticeNormRow8 (1 : ClassIndex) • hessianRow8 (1 : ClassIndex) =
      (2 : ℤ) • (homBasisRow8 (1 : ClassIndex) * normDiagonal * (homBasisRow8 (1 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_8_col_2 :
    latticeNormRow8 (2 : ClassIndex) • hessianRow8 (2 : ClassIndex) =
      (2 : ℤ) • (homBasisRow8 (2 : ClassIndex) * normDiagonal * (homBasisRow8 (2 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_8_col_3 :
    latticeNormRow8 (3 : ClassIndex) • hessianRow8 (3 : ClassIndex) =
      (2 : ℤ) • (homBasisRow8 (3 : ClassIndex) * normDiagonal * (homBasisRow8 (3 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_8_col_4 :
    latticeNormRow8 (4 : ClassIndex) • hessianRow8 (4 : ClassIndex) =
      (2 : ℤ) • (homBasisRow8 (4 : ClassIndex) * normDiagonal * (homBasisRow8 (4 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_8_col_5 :
    latticeNormRow8 (5 : ClassIndex) • hessianRow8 (5 : ClassIndex) =
      (2 : ℤ) • (homBasisRow8 (5 : ClassIndex) * normDiagonal * (homBasisRow8 (5 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_8_col_6 :
    latticeNormRow8 (6 : ClassIndex) • hessianRow8 (6 : ClassIndex) =
      (2 : ℤ) • (homBasisRow8 (6 : ClassIndex) * normDiagonal * (homBasisRow8 (6 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_8_col_7 :
    latticeNormRow8 (7 : ClassIndex) • hessianRow8 (7 : ClassIndex) =
      (2 : ℤ) • (homBasisRow8 (7 : ClassIndex) * normDiagonal * (homBasisRow8 (7 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_8_col_8 :
    latticeNormRow8 (8 : ClassIndex) • hessianRow8 (8 : ClassIndex) =
      (2 : ℤ) • (homBasisRow8 (8 : ClassIndex) * normDiagonal * (homBasisRow8 (8 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_8_col_9 :
    latticeNormRow8 (9 : ClassIndex) • hessianRow8 (9 : ClassIndex) =
      (2 : ℤ) • (homBasisRow8 (9 : ClassIndex) * normDiagonal * (homBasisRow8 (9 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_8_col_10 :
    latticeNormRow8 (10 : ClassIndex) • hessianRow8 (10 : ClassIndex) =
      (2 : ℤ) • (homBasisRow8 (10 : ClassIndex) * normDiagonal * (homBasisRow8 (10 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_8_col_11 :
    latticeNormRow8 (11 : ClassIndex) • hessianRow8 (11 : ClassIndex) =
      (2 : ℤ) • (homBasisRow8 (11 : ClassIndex) * normDiagonal * (homBasisRow8 (11 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_8_col_12 :
    latticeNormRow8 (12 : ClassIndex) • hessianRow8 (12 : ClassIndex) =
      (2 : ℤ) • (homBasisRow8 (12 : ClassIndex) * normDiagonal * (homBasisRow8 (12 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_8_col_13 :
    latticeNormRow8 (13 : ClassIndex) • hessianRow8 (13 : ClassIndex) =
      (2 : ℤ) • (homBasisRow8 (13 : ClassIndex) * normDiagonal * (homBasisRow8 (13 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_8_col_14 :
    latticeNormRow8 (14 : ClassIndex) • hessianRow8 (14 : ClassIndex) =
      (2 : ℤ) • (homBasisRow8 (14 : ClassIndex) * normDiagonal * (homBasisRow8 (14 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_8 :
    ∀ j, latticeNormRow8 j • hessianRow8 j =
      (2 : ℤ) • (homBasisRow8 j * normDiagonal * (homBasisRow8 j)ᵀ) := by
  intro j
  fin_cases j
  exact certificate_hessian_basis_factorization_row_8_col_0
  exact certificate_hessian_basis_factorization_row_8_col_1
  exact certificate_hessian_basis_factorization_row_8_col_2
  exact certificate_hessian_basis_factorization_row_8_col_3
  exact certificate_hessian_basis_factorization_row_8_col_4
  exact certificate_hessian_basis_factorization_row_8_col_5
  exact certificate_hessian_basis_factorization_row_8_col_6
  exact certificate_hessian_basis_factorization_row_8_col_7
  exact certificate_hessian_basis_factorization_row_8_col_8
  exact certificate_hessian_basis_factorization_row_8_col_9
  exact certificate_hessian_basis_factorization_row_8_col_10
  exact certificate_hessian_basis_factorization_row_8_col_11
  exact certificate_hessian_basis_factorization_row_8_col_12
  exact certificate_hessian_basis_factorization_row_8_col_13
  exact certificate_hessian_basis_factorization_row_8_col_14

end RHClose.HomShellData167
