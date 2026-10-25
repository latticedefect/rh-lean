/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row13
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_basis_factorization_row_13_col_0 :
    latticeNormRow13 (0 : ClassIndex) • hessianRow13 (0 : ClassIndex) =
      (2 : ℤ) • (homBasisRow13 (0 : ClassIndex) * normDiagonal * (homBasisRow13 (0 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_13_col_1 :
    latticeNormRow13 (1 : ClassIndex) • hessianRow13 (1 : ClassIndex) =
      (2 : ℤ) • (homBasisRow13 (1 : ClassIndex) * normDiagonal * (homBasisRow13 (1 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_13_col_2 :
    latticeNormRow13 (2 : ClassIndex) • hessianRow13 (2 : ClassIndex) =
      (2 : ℤ) • (homBasisRow13 (2 : ClassIndex) * normDiagonal * (homBasisRow13 (2 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_13_col_3 :
    latticeNormRow13 (3 : ClassIndex) • hessianRow13 (3 : ClassIndex) =
      (2 : ℤ) • (homBasisRow13 (3 : ClassIndex) * normDiagonal * (homBasisRow13 (3 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_13_col_4 :
    latticeNormRow13 (4 : ClassIndex) • hessianRow13 (4 : ClassIndex) =
      (2 : ℤ) • (homBasisRow13 (4 : ClassIndex) * normDiagonal * (homBasisRow13 (4 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_13_col_5 :
    latticeNormRow13 (5 : ClassIndex) • hessianRow13 (5 : ClassIndex) =
      (2 : ℤ) • (homBasisRow13 (5 : ClassIndex) * normDiagonal * (homBasisRow13 (5 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_13_col_6 :
    latticeNormRow13 (6 : ClassIndex) • hessianRow13 (6 : ClassIndex) =
      (2 : ℤ) • (homBasisRow13 (6 : ClassIndex) * normDiagonal * (homBasisRow13 (6 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_13_col_7 :
    latticeNormRow13 (7 : ClassIndex) • hessianRow13 (7 : ClassIndex) =
      (2 : ℤ) • (homBasisRow13 (7 : ClassIndex) * normDiagonal * (homBasisRow13 (7 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_13_col_8 :
    latticeNormRow13 (8 : ClassIndex) • hessianRow13 (8 : ClassIndex) =
      (2 : ℤ) • (homBasisRow13 (8 : ClassIndex) * normDiagonal * (homBasisRow13 (8 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_13_col_9 :
    latticeNormRow13 (9 : ClassIndex) • hessianRow13 (9 : ClassIndex) =
      (2 : ℤ) • (homBasisRow13 (9 : ClassIndex) * normDiagonal * (homBasisRow13 (9 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_13_col_10 :
    latticeNormRow13 (10 : ClassIndex) • hessianRow13 (10 : ClassIndex) =
      (2 : ℤ) • (homBasisRow13 (10 : ClassIndex) * normDiagonal * (homBasisRow13 (10 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_13_col_11 :
    latticeNormRow13 (11 : ClassIndex) • hessianRow13 (11 : ClassIndex) =
      (2 : ℤ) • (homBasisRow13 (11 : ClassIndex) * normDiagonal * (homBasisRow13 (11 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_13_col_12 :
    latticeNormRow13 (12 : ClassIndex) • hessianRow13 (12 : ClassIndex) =
      (2 : ℤ) • (homBasisRow13 (12 : ClassIndex) * normDiagonal * (homBasisRow13 (12 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_13_col_13 :
    latticeNormRow13 (13 : ClassIndex) • hessianRow13 (13 : ClassIndex) =
      (2 : ℤ) • (homBasisRow13 (13 : ClassIndex) * normDiagonal * (homBasisRow13 (13 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_13_col_14 :
    latticeNormRow13 (14 : ClassIndex) • hessianRow13 (14 : ClassIndex) =
      (2 : ℤ) • (homBasisRow13 (14 : ClassIndex) * normDiagonal * (homBasisRow13 (14 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_13 :
    ∀ j, latticeNormRow13 j • hessianRow13 j =
      (2 : ℤ) • (homBasisRow13 j * normDiagonal * (homBasisRow13 j)ᵀ) := by
  intro j
  fin_cases j
  exact certificate_hessian_basis_factorization_row_13_col_0
  exact certificate_hessian_basis_factorization_row_13_col_1
  exact certificate_hessian_basis_factorization_row_13_col_2
  exact certificate_hessian_basis_factorization_row_13_col_3
  exact certificate_hessian_basis_factorization_row_13_col_4
  exact certificate_hessian_basis_factorization_row_13_col_5
  exact certificate_hessian_basis_factorization_row_13_col_6
  exact certificate_hessian_basis_factorization_row_13_col_7
  exact certificate_hessian_basis_factorization_row_13_col_8
  exact certificate_hessian_basis_factorization_row_13_col_9
  exact certificate_hessian_basis_factorization_row_13_col_10
  exact certificate_hessian_basis_factorization_row_13_col_11
  exact certificate_hessian_basis_factorization_row_13_col_12
  exact certificate_hessian_basis_factorization_row_13_col_13
  exact certificate_hessian_basis_factorization_row_13_col_14

end RHClose.HomShellData167
