/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row9
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_basis_factorization_row_9_col_0 :
    latticeNormRow9 (0 : ClassIndex) • hessianRow9 (0 : ClassIndex) =
      (2 : ℤ) • (homBasisRow9 (0 : ClassIndex) * normDiagonal * (homBasisRow9 (0 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_9_col_1 :
    latticeNormRow9 (1 : ClassIndex) • hessianRow9 (1 : ClassIndex) =
      (2 : ℤ) • (homBasisRow9 (1 : ClassIndex) * normDiagonal * (homBasisRow9 (1 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_9_col_2 :
    latticeNormRow9 (2 : ClassIndex) • hessianRow9 (2 : ClassIndex) =
      (2 : ℤ) • (homBasisRow9 (2 : ClassIndex) * normDiagonal * (homBasisRow9 (2 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_9_col_3 :
    latticeNormRow9 (3 : ClassIndex) • hessianRow9 (3 : ClassIndex) =
      (2 : ℤ) • (homBasisRow9 (3 : ClassIndex) * normDiagonal * (homBasisRow9 (3 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_9_col_4 :
    latticeNormRow9 (4 : ClassIndex) • hessianRow9 (4 : ClassIndex) =
      (2 : ℤ) • (homBasisRow9 (4 : ClassIndex) * normDiagonal * (homBasisRow9 (4 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_9_col_5 :
    latticeNormRow9 (5 : ClassIndex) • hessianRow9 (5 : ClassIndex) =
      (2 : ℤ) • (homBasisRow9 (5 : ClassIndex) * normDiagonal * (homBasisRow9 (5 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_9_col_6 :
    latticeNormRow9 (6 : ClassIndex) • hessianRow9 (6 : ClassIndex) =
      (2 : ℤ) • (homBasisRow9 (6 : ClassIndex) * normDiagonal * (homBasisRow9 (6 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_9_col_7 :
    latticeNormRow9 (7 : ClassIndex) • hessianRow9 (7 : ClassIndex) =
      (2 : ℤ) • (homBasisRow9 (7 : ClassIndex) * normDiagonal * (homBasisRow9 (7 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_9_col_8 :
    latticeNormRow9 (8 : ClassIndex) • hessianRow9 (8 : ClassIndex) =
      (2 : ℤ) • (homBasisRow9 (8 : ClassIndex) * normDiagonal * (homBasisRow9 (8 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_9_col_9 :
    latticeNormRow9 (9 : ClassIndex) • hessianRow9 (9 : ClassIndex) =
      (2 : ℤ) • (homBasisRow9 (9 : ClassIndex) * normDiagonal * (homBasisRow9 (9 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_9_col_10 :
    latticeNormRow9 (10 : ClassIndex) • hessianRow9 (10 : ClassIndex) =
      (2 : ℤ) • (homBasisRow9 (10 : ClassIndex) * normDiagonal * (homBasisRow9 (10 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_9_col_11 :
    latticeNormRow9 (11 : ClassIndex) • hessianRow9 (11 : ClassIndex) =
      (2 : ℤ) • (homBasisRow9 (11 : ClassIndex) * normDiagonal * (homBasisRow9 (11 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_9_col_12 :
    latticeNormRow9 (12 : ClassIndex) • hessianRow9 (12 : ClassIndex) =
      (2 : ℤ) • (homBasisRow9 (12 : ClassIndex) * normDiagonal * (homBasisRow9 (12 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_9_col_13 :
    latticeNormRow9 (13 : ClassIndex) • hessianRow9 (13 : ClassIndex) =
      (2 : ℤ) • (homBasisRow9 (13 : ClassIndex) * normDiagonal * (homBasisRow9 (13 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_9_col_14 :
    latticeNormRow9 (14 : ClassIndex) • hessianRow9 (14 : ClassIndex) =
      (2 : ℤ) • (homBasisRow9 (14 : ClassIndex) * normDiagonal * (homBasisRow9 (14 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_9 :
    ∀ j, latticeNormRow9 j • hessianRow9 j =
      (2 : ℤ) • (homBasisRow9 j * normDiagonal * (homBasisRow9 j)ᵀ) := by
  intro j
  fin_cases j
  exact certificate_hessian_basis_factorization_row_9_col_0
  exact certificate_hessian_basis_factorization_row_9_col_1
  exact certificate_hessian_basis_factorization_row_9_col_2
  exact certificate_hessian_basis_factorization_row_9_col_3
  exact certificate_hessian_basis_factorization_row_9_col_4
  exact certificate_hessian_basis_factorization_row_9_col_5
  exact certificate_hessian_basis_factorization_row_9_col_6
  exact certificate_hessian_basis_factorization_row_9_col_7
  exact certificate_hessian_basis_factorization_row_9_col_8
  exact certificate_hessian_basis_factorization_row_9_col_9
  exact certificate_hessian_basis_factorization_row_9_col_10
  exact certificate_hessian_basis_factorization_row_9_col_11
  exact certificate_hessian_basis_factorization_row_9_col_12
  exact certificate_hessian_basis_factorization_row_9_col_13
  exact certificate_hessian_basis_factorization_row_9_col_14

end RHClose.HomShellData167
