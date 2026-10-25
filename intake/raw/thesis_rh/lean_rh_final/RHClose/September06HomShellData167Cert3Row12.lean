/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row12
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_basis_factorization_row_12_col_0 :
    latticeNormRow12 (0 : ClassIndex) • hessianRow12 (0 : ClassIndex) =
      (2 : ℤ) • (homBasisRow12 (0 : ClassIndex) * normDiagonal * (homBasisRow12 (0 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_12_col_1 :
    latticeNormRow12 (1 : ClassIndex) • hessianRow12 (1 : ClassIndex) =
      (2 : ℤ) • (homBasisRow12 (1 : ClassIndex) * normDiagonal * (homBasisRow12 (1 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_12_col_2 :
    latticeNormRow12 (2 : ClassIndex) • hessianRow12 (2 : ClassIndex) =
      (2 : ℤ) • (homBasisRow12 (2 : ClassIndex) * normDiagonal * (homBasisRow12 (2 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_12_col_3 :
    latticeNormRow12 (3 : ClassIndex) • hessianRow12 (3 : ClassIndex) =
      (2 : ℤ) • (homBasisRow12 (3 : ClassIndex) * normDiagonal * (homBasisRow12 (3 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_12_col_4 :
    latticeNormRow12 (4 : ClassIndex) • hessianRow12 (4 : ClassIndex) =
      (2 : ℤ) • (homBasisRow12 (4 : ClassIndex) * normDiagonal * (homBasisRow12 (4 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_12_col_5 :
    latticeNormRow12 (5 : ClassIndex) • hessianRow12 (5 : ClassIndex) =
      (2 : ℤ) • (homBasisRow12 (5 : ClassIndex) * normDiagonal * (homBasisRow12 (5 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_12_col_6 :
    latticeNormRow12 (6 : ClassIndex) • hessianRow12 (6 : ClassIndex) =
      (2 : ℤ) • (homBasisRow12 (6 : ClassIndex) * normDiagonal * (homBasisRow12 (6 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_12_col_7 :
    latticeNormRow12 (7 : ClassIndex) • hessianRow12 (7 : ClassIndex) =
      (2 : ℤ) • (homBasisRow12 (7 : ClassIndex) * normDiagonal * (homBasisRow12 (7 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_12_col_8 :
    latticeNormRow12 (8 : ClassIndex) • hessianRow12 (8 : ClassIndex) =
      (2 : ℤ) • (homBasisRow12 (8 : ClassIndex) * normDiagonal * (homBasisRow12 (8 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_12_col_9 :
    latticeNormRow12 (9 : ClassIndex) • hessianRow12 (9 : ClassIndex) =
      (2 : ℤ) • (homBasisRow12 (9 : ClassIndex) * normDiagonal * (homBasisRow12 (9 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_12_col_10 :
    latticeNormRow12 (10 : ClassIndex) • hessianRow12 (10 : ClassIndex) =
      (2 : ℤ) • (homBasisRow12 (10 : ClassIndex) * normDiagonal * (homBasisRow12 (10 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_12_col_11 :
    latticeNormRow12 (11 : ClassIndex) • hessianRow12 (11 : ClassIndex) =
      (2 : ℤ) • (homBasisRow12 (11 : ClassIndex) * normDiagonal * (homBasisRow12 (11 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_12_col_12 :
    latticeNormRow12 (12 : ClassIndex) • hessianRow12 (12 : ClassIndex) =
      (2 : ℤ) • (homBasisRow12 (12 : ClassIndex) * normDiagonal * (homBasisRow12 (12 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_12_col_13 :
    latticeNormRow12 (13 : ClassIndex) • hessianRow12 (13 : ClassIndex) =
      (2 : ℤ) • (homBasisRow12 (13 : ClassIndex) * normDiagonal * (homBasisRow12 (13 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_12_col_14 :
    latticeNormRow12 (14 : ClassIndex) • hessianRow12 (14 : ClassIndex) =
      (2 : ℤ) • (homBasisRow12 (14 : ClassIndex) * normDiagonal * (homBasisRow12 (14 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_12 :
    ∀ j, latticeNormRow12 j • hessianRow12 j =
      (2 : ℤ) • (homBasisRow12 j * normDiagonal * (homBasisRow12 j)ᵀ) := by
  intro j
  fin_cases j
  exact certificate_hessian_basis_factorization_row_12_col_0
  exact certificate_hessian_basis_factorization_row_12_col_1
  exact certificate_hessian_basis_factorization_row_12_col_2
  exact certificate_hessian_basis_factorization_row_12_col_3
  exact certificate_hessian_basis_factorization_row_12_col_4
  exact certificate_hessian_basis_factorization_row_12_col_5
  exact certificate_hessian_basis_factorization_row_12_col_6
  exact certificate_hessian_basis_factorization_row_12_col_7
  exact certificate_hessian_basis_factorization_row_12_col_8
  exact certificate_hessian_basis_factorization_row_12_col_9
  exact certificate_hessian_basis_factorization_row_12_col_10
  exact certificate_hessian_basis_factorization_row_12_col_11
  exact certificate_hessian_basis_factorization_row_12_col_12
  exact certificate_hessian_basis_factorization_row_12_col_13
  exact certificate_hessian_basis_factorization_row_12_col_14

end RHClose.HomShellData167
