/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row0
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_basis_factorization_row_0_col_0 :
    latticeNormRow0 (0 : ClassIndex) • hessianRow0 (0 : ClassIndex) =
      (2 : ℤ) • (homBasisRow0 (0 : ClassIndex) * normDiagonal * (homBasisRow0 (0 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_0_col_1 :
    latticeNormRow0 (1 : ClassIndex) • hessianRow0 (1 : ClassIndex) =
      (2 : ℤ) • (homBasisRow0 (1 : ClassIndex) * normDiagonal * (homBasisRow0 (1 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_0_col_2 :
    latticeNormRow0 (2 : ClassIndex) • hessianRow0 (2 : ClassIndex) =
      (2 : ℤ) • (homBasisRow0 (2 : ClassIndex) * normDiagonal * (homBasisRow0 (2 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_0_col_3 :
    latticeNormRow0 (3 : ClassIndex) • hessianRow0 (3 : ClassIndex) =
      (2 : ℤ) • (homBasisRow0 (3 : ClassIndex) * normDiagonal * (homBasisRow0 (3 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_0_col_4 :
    latticeNormRow0 (4 : ClassIndex) • hessianRow0 (4 : ClassIndex) =
      (2 : ℤ) • (homBasisRow0 (4 : ClassIndex) * normDiagonal * (homBasisRow0 (4 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_0_col_5 :
    latticeNormRow0 (5 : ClassIndex) • hessianRow0 (5 : ClassIndex) =
      (2 : ℤ) • (homBasisRow0 (5 : ClassIndex) * normDiagonal * (homBasisRow0 (5 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_0_col_6 :
    latticeNormRow0 (6 : ClassIndex) • hessianRow0 (6 : ClassIndex) =
      (2 : ℤ) • (homBasisRow0 (6 : ClassIndex) * normDiagonal * (homBasisRow0 (6 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_0_col_7 :
    latticeNormRow0 (7 : ClassIndex) • hessianRow0 (7 : ClassIndex) =
      (2 : ℤ) • (homBasisRow0 (7 : ClassIndex) * normDiagonal * (homBasisRow0 (7 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_0_col_8 :
    latticeNormRow0 (8 : ClassIndex) • hessianRow0 (8 : ClassIndex) =
      (2 : ℤ) • (homBasisRow0 (8 : ClassIndex) * normDiagonal * (homBasisRow0 (8 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_0_col_9 :
    latticeNormRow0 (9 : ClassIndex) • hessianRow0 (9 : ClassIndex) =
      (2 : ℤ) • (homBasisRow0 (9 : ClassIndex) * normDiagonal * (homBasisRow0 (9 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_0_col_10 :
    latticeNormRow0 (10 : ClassIndex) • hessianRow0 (10 : ClassIndex) =
      (2 : ℤ) • (homBasisRow0 (10 : ClassIndex) * normDiagonal * (homBasisRow0 (10 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_0_col_11 :
    latticeNormRow0 (11 : ClassIndex) • hessianRow0 (11 : ClassIndex) =
      (2 : ℤ) • (homBasisRow0 (11 : ClassIndex) * normDiagonal * (homBasisRow0 (11 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_0_col_12 :
    latticeNormRow0 (12 : ClassIndex) • hessianRow0 (12 : ClassIndex) =
      (2 : ℤ) • (homBasisRow0 (12 : ClassIndex) * normDiagonal * (homBasisRow0 (12 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_0_col_13 :
    latticeNormRow0 (13 : ClassIndex) • hessianRow0 (13 : ClassIndex) =
      (2 : ℤ) • (homBasisRow0 (13 : ClassIndex) * normDiagonal * (homBasisRow0 (13 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_0_col_14 :
    latticeNormRow0 (14 : ClassIndex) • hessianRow0 (14 : ClassIndex) =
      (2 : ℤ) • (homBasisRow0 (14 : ClassIndex) * normDiagonal * (homBasisRow0 (14 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_0 :
    ∀ j, latticeNormRow0 j • hessianRow0 j =
      (2 : ℤ) • (homBasisRow0 j * normDiagonal * (homBasisRow0 j)ᵀ) := by
  intro j
  fin_cases j
  exact certificate_hessian_basis_factorization_row_0_col_0
  exact certificate_hessian_basis_factorization_row_0_col_1
  exact certificate_hessian_basis_factorization_row_0_col_2
  exact certificate_hessian_basis_factorization_row_0_col_3
  exact certificate_hessian_basis_factorization_row_0_col_4
  exact certificate_hessian_basis_factorization_row_0_col_5
  exact certificate_hessian_basis_factorization_row_0_col_6
  exact certificate_hessian_basis_factorization_row_0_col_7
  exact certificate_hessian_basis_factorization_row_0_col_8
  exact certificate_hessian_basis_factorization_row_0_col_9
  exact certificate_hessian_basis_factorization_row_0_col_10
  exact certificate_hessian_basis_factorization_row_0_col_11
  exact certificate_hessian_basis_factorization_row_0_col_12
  exact certificate_hessian_basis_factorization_row_0_col_13
  exact certificate_hessian_basis_factorization_row_0_col_14

end RHClose.HomShellData167
