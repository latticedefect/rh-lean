/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row6
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_basis_factorization_row_6_col_0 :
    latticeNormRow6 (0 : ClassIndex) • hessianRow6 (0 : ClassIndex) =
      (2 : ℤ) • (homBasisRow6 (0 : ClassIndex) * normDiagonal * (homBasisRow6 (0 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_6_col_1 :
    latticeNormRow6 (1 : ClassIndex) • hessianRow6 (1 : ClassIndex) =
      (2 : ℤ) • (homBasisRow6 (1 : ClassIndex) * normDiagonal * (homBasisRow6 (1 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_6_col_2 :
    latticeNormRow6 (2 : ClassIndex) • hessianRow6 (2 : ClassIndex) =
      (2 : ℤ) • (homBasisRow6 (2 : ClassIndex) * normDiagonal * (homBasisRow6 (2 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_6_col_3 :
    latticeNormRow6 (3 : ClassIndex) • hessianRow6 (3 : ClassIndex) =
      (2 : ℤ) • (homBasisRow6 (3 : ClassIndex) * normDiagonal * (homBasisRow6 (3 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_6_col_4 :
    latticeNormRow6 (4 : ClassIndex) • hessianRow6 (4 : ClassIndex) =
      (2 : ℤ) • (homBasisRow6 (4 : ClassIndex) * normDiagonal * (homBasisRow6 (4 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_6_col_5 :
    latticeNormRow6 (5 : ClassIndex) • hessianRow6 (5 : ClassIndex) =
      (2 : ℤ) • (homBasisRow6 (5 : ClassIndex) * normDiagonal * (homBasisRow6 (5 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_6_col_6 :
    latticeNormRow6 (6 : ClassIndex) • hessianRow6 (6 : ClassIndex) =
      (2 : ℤ) • (homBasisRow6 (6 : ClassIndex) * normDiagonal * (homBasisRow6 (6 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_6_col_7 :
    latticeNormRow6 (7 : ClassIndex) • hessianRow6 (7 : ClassIndex) =
      (2 : ℤ) • (homBasisRow6 (7 : ClassIndex) * normDiagonal * (homBasisRow6 (7 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_6_col_8 :
    latticeNormRow6 (8 : ClassIndex) • hessianRow6 (8 : ClassIndex) =
      (2 : ℤ) • (homBasisRow6 (8 : ClassIndex) * normDiagonal * (homBasisRow6 (8 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_6_col_9 :
    latticeNormRow6 (9 : ClassIndex) • hessianRow6 (9 : ClassIndex) =
      (2 : ℤ) • (homBasisRow6 (9 : ClassIndex) * normDiagonal * (homBasisRow6 (9 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_6_col_10 :
    latticeNormRow6 (10 : ClassIndex) • hessianRow6 (10 : ClassIndex) =
      (2 : ℤ) • (homBasisRow6 (10 : ClassIndex) * normDiagonal * (homBasisRow6 (10 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_6_col_11 :
    latticeNormRow6 (11 : ClassIndex) • hessianRow6 (11 : ClassIndex) =
      (2 : ℤ) • (homBasisRow6 (11 : ClassIndex) * normDiagonal * (homBasisRow6 (11 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_6_col_12 :
    latticeNormRow6 (12 : ClassIndex) • hessianRow6 (12 : ClassIndex) =
      (2 : ℤ) • (homBasisRow6 (12 : ClassIndex) * normDiagonal * (homBasisRow6 (12 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_6_col_13 :
    latticeNormRow6 (13 : ClassIndex) • hessianRow6 (13 : ClassIndex) =
      (2 : ℤ) • (homBasisRow6 (13 : ClassIndex) * normDiagonal * (homBasisRow6 (13 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_6_col_14 :
    latticeNormRow6 (14 : ClassIndex) • hessianRow6 (14 : ClassIndex) =
      (2 : ℤ) • (homBasisRow6 (14 : ClassIndex) * normDiagonal * (homBasisRow6 (14 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_6 :
    ∀ j, latticeNormRow6 j • hessianRow6 j =
      (2 : ℤ) • (homBasisRow6 j * normDiagonal * (homBasisRow6 j)ᵀ) := by
  intro j
  fin_cases j
  exact certificate_hessian_basis_factorization_row_6_col_0
  exact certificate_hessian_basis_factorization_row_6_col_1
  exact certificate_hessian_basis_factorization_row_6_col_2
  exact certificate_hessian_basis_factorization_row_6_col_3
  exact certificate_hessian_basis_factorization_row_6_col_4
  exact certificate_hessian_basis_factorization_row_6_col_5
  exact certificate_hessian_basis_factorization_row_6_col_6
  exact certificate_hessian_basis_factorization_row_6_col_7
  exact certificate_hessian_basis_factorization_row_6_col_8
  exact certificate_hessian_basis_factorization_row_6_col_9
  exact certificate_hessian_basis_factorization_row_6_col_10
  exact certificate_hessian_basis_factorization_row_6_col_11
  exact certificate_hessian_basis_factorization_row_6_col_12
  exact certificate_hessian_basis_factorization_row_6_col_13
  exact certificate_hessian_basis_factorization_row_6_col_14

end RHClose.HomShellData167
