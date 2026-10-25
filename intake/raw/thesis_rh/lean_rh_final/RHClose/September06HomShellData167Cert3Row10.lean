/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row10
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_basis_factorization_row_10_col_0 :
    latticeNormRow10 (0 : ClassIndex) • hessianRow10 (0 : ClassIndex) =
      (2 : ℤ) • (homBasisRow10 (0 : ClassIndex) * normDiagonal * (homBasisRow10 (0 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_10_col_1 :
    latticeNormRow10 (1 : ClassIndex) • hessianRow10 (1 : ClassIndex) =
      (2 : ℤ) • (homBasisRow10 (1 : ClassIndex) * normDiagonal * (homBasisRow10 (1 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_10_col_2 :
    latticeNormRow10 (2 : ClassIndex) • hessianRow10 (2 : ClassIndex) =
      (2 : ℤ) • (homBasisRow10 (2 : ClassIndex) * normDiagonal * (homBasisRow10 (2 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_10_col_3 :
    latticeNormRow10 (3 : ClassIndex) • hessianRow10 (3 : ClassIndex) =
      (2 : ℤ) • (homBasisRow10 (3 : ClassIndex) * normDiagonal * (homBasisRow10 (3 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_10_col_4 :
    latticeNormRow10 (4 : ClassIndex) • hessianRow10 (4 : ClassIndex) =
      (2 : ℤ) • (homBasisRow10 (4 : ClassIndex) * normDiagonal * (homBasisRow10 (4 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_10_col_5 :
    latticeNormRow10 (5 : ClassIndex) • hessianRow10 (5 : ClassIndex) =
      (2 : ℤ) • (homBasisRow10 (5 : ClassIndex) * normDiagonal * (homBasisRow10 (5 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_10_col_6 :
    latticeNormRow10 (6 : ClassIndex) • hessianRow10 (6 : ClassIndex) =
      (2 : ℤ) • (homBasisRow10 (6 : ClassIndex) * normDiagonal * (homBasisRow10 (6 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_10_col_7 :
    latticeNormRow10 (7 : ClassIndex) • hessianRow10 (7 : ClassIndex) =
      (2 : ℤ) • (homBasisRow10 (7 : ClassIndex) * normDiagonal * (homBasisRow10 (7 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_10_col_8 :
    latticeNormRow10 (8 : ClassIndex) • hessianRow10 (8 : ClassIndex) =
      (2 : ℤ) • (homBasisRow10 (8 : ClassIndex) * normDiagonal * (homBasisRow10 (8 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_10_col_9 :
    latticeNormRow10 (9 : ClassIndex) • hessianRow10 (9 : ClassIndex) =
      (2 : ℤ) • (homBasisRow10 (9 : ClassIndex) * normDiagonal * (homBasisRow10 (9 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_10_col_10 :
    latticeNormRow10 (10 : ClassIndex) • hessianRow10 (10 : ClassIndex) =
      (2 : ℤ) • (homBasisRow10 (10 : ClassIndex) * normDiagonal * (homBasisRow10 (10 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_10_col_11 :
    latticeNormRow10 (11 : ClassIndex) • hessianRow10 (11 : ClassIndex) =
      (2 : ℤ) • (homBasisRow10 (11 : ClassIndex) * normDiagonal * (homBasisRow10 (11 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_10_col_12 :
    latticeNormRow10 (12 : ClassIndex) • hessianRow10 (12 : ClassIndex) =
      (2 : ℤ) • (homBasisRow10 (12 : ClassIndex) * normDiagonal * (homBasisRow10 (12 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_10_col_13 :
    latticeNormRow10 (13 : ClassIndex) • hessianRow10 (13 : ClassIndex) =
      (2 : ℤ) • (homBasisRow10 (13 : ClassIndex) * normDiagonal * (homBasisRow10 (13 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_10_col_14 :
    latticeNormRow10 (14 : ClassIndex) • hessianRow10 (14 : ClassIndex) =
      (2 : ℤ) • (homBasisRow10 (14 : ClassIndex) * normDiagonal * (homBasisRow10 (14 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_10 :
    ∀ j, latticeNormRow10 j • hessianRow10 j =
      (2 : ℤ) • (homBasisRow10 j * normDiagonal * (homBasisRow10 j)ᵀ) := by
  intro j
  fin_cases j
  exact certificate_hessian_basis_factorization_row_10_col_0
  exact certificate_hessian_basis_factorization_row_10_col_1
  exact certificate_hessian_basis_factorization_row_10_col_2
  exact certificate_hessian_basis_factorization_row_10_col_3
  exact certificate_hessian_basis_factorization_row_10_col_4
  exact certificate_hessian_basis_factorization_row_10_col_5
  exact certificate_hessian_basis_factorization_row_10_col_6
  exact certificate_hessian_basis_factorization_row_10_col_7
  exact certificate_hessian_basis_factorization_row_10_col_8
  exact certificate_hessian_basis_factorization_row_10_col_9
  exact certificate_hessian_basis_factorization_row_10_col_10
  exact certificate_hessian_basis_factorization_row_10_col_11
  exact certificate_hessian_basis_factorization_row_10_col_12
  exact certificate_hessian_basis_factorization_row_10_col_13
  exact certificate_hessian_basis_factorization_row_10_col_14

end RHClose.HomShellData167
