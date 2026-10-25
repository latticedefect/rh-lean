/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row11
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellData167

open Matrix

set_option Elab.async false

theorem certificate_hessian_basis_factorization_row_11_col_0 :
    latticeNormRow11 (0 : ClassIndex) • hessianRow11 (0 : ClassIndex) =
      (2 : ℤ) • (homBasisRow11 (0 : ClassIndex) * normDiagonal * (homBasisRow11 (0 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_11_col_1 :
    latticeNormRow11 (1 : ClassIndex) • hessianRow11 (1 : ClassIndex) =
      (2 : ℤ) • (homBasisRow11 (1 : ClassIndex) * normDiagonal * (homBasisRow11 (1 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_11_col_2 :
    latticeNormRow11 (2 : ClassIndex) • hessianRow11 (2 : ClassIndex) =
      (2 : ℤ) • (homBasisRow11 (2 : ClassIndex) * normDiagonal * (homBasisRow11 (2 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_11_col_3 :
    latticeNormRow11 (3 : ClassIndex) • hessianRow11 (3 : ClassIndex) =
      (2 : ℤ) • (homBasisRow11 (3 : ClassIndex) * normDiagonal * (homBasisRow11 (3 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_11_col_4 :
    latticeNormRow11 (4 : ClassIndex) • hessianRow11 (4 : ClassIndex) =
      (2 : ℤ) • (homBasisRow11 (4 : ClassIndex) * normDiagonal * (homBasisRow11 (4 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_11_col_5 :
    latticeNormRow11 (5 : ClassIndex) • hessianRow11 (5 : ClassIndex) =
      (2 : ℤ) • (homBasisRow11 (5 : ClassIndex) * normDiagonal * (homBasisRow11 (5 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_11_col_6 :
    latticeNormRow11 (6 : ClassIndex) • hessianRow11 (6 : ClassIndex) =
      (2 : ℤ) • (homBasisRow11 (6 : ClassIndex) * normDiagonal * (homBasisRow11 (6 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_11_col_7 :
    latticeNormRow11 (7 : ClassIndex) • hessianRow11 (7 : ClassIndex) =
      (2 : ℤ) • (homBasisRow11 (7 : ClassIndex) * normDiagonal * (homBasisRow11 (7 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_11_col_8 :
    latticeNormRow11 (8 : ClassIndex) • hessianRow11 (8 : ClassIndex) =
      (2 : ℤ) • (homBasisRow11 (8 : ClassIndex) * normDiagonal * (homBasisRow11 (8 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_11_col_9 :
    latticeNormRow11 (9 : ClassIndex) • hessianRow11 (9 : ClassIndex) =
      (2 : ℤ) • (homBasisRow11 (9 : ClassIndex) * normDiagonal * (homBasisRow11 (9 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_11_col_10 :
    latticeNormRow11 (10 : ClassIndex) • hessianRow11 (10 : ClassIndex) =
      (2 : ℤ) • (homBasisRow11 (10 : ClassIndex) * normDiagonal * (homBasisRow11 (10 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_11_col_11 :
    latticeNormRow11 (11 : ClassIndex) • hessianRow11 (11 : ClassIndex) =
      (2 : ℤ) • (homBasisRow11 (11 : ClassIndex) * normDiagonal * (homBasisRow11 (11 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_11_col_12 :
    latticeNormRow11 (12 : ClassIndex) • hessianRow11 (12 : ClassIndex) =
      (2 : ℤ) • (homBasisRow11 (12 : ClassIndex) * normDiagonal * (homBasisRow11 (12 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_11_col_13 :
    latticeNormRow11 (13 : ClassIndex) • hessianRow11 (13 : ClassIndex) =
      (2 : ℤ) • (homBasisRow11 (13 : ClassIndex) * normDiagonal * (homBasisRow11 (13 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_11_col_14 :
    latticeNormRow11 (14 : ClassIndex) • hessianRow11 (14 : ClassIndex) =
      (2 : ℤ) • (homBasisRow11 (14 : ClassIndex) * normDiagonal * (homBasisRow11 (14 : ClassIndex))ᵀ) :=
  of_decide_eq_true rfl

theorem certificate_hessian_basis_factorization_row_11 :
    ∀ j, latticeNormRow11 j • hessianRow11 j =
      (2 : ℤ) • (homBasisRow11 j * normDiagonal * (homBasisRow11 j)ᵀ) := by
  intro j
  fin_cases j
  exact certificate_hessian_basis_factorization_row_11_col_0
  exact certificate_hessian_basis_factorization_row_11_col_1
  exact certificate_hessian_basis_factorization_row_11_col_2
  exact certificate_hessian_basis_factorization_row_11_col_3
  exact certificate_hessian_basis_factorization_row_11_col_4
  exact certificate_hessian_basis_factorization_row_11_col_5
  exact certificate_hessian_basis_factorization_row_11_col_6
  exact certificate_hessian_basis_factorization_row_11_col_7
  exact certificate_hessian_basis_factorization_row_11_col_8
  exact certificate_hessian_basis_factorization_row_11_col_9
  exact certificate_hessian_basis_factorization_row_11_col_10
  exact certificate_hessian_basis_factorization_row_11_col_11
  exact certificate_hessian_basis_factorization_row_11_col_12
  exact certificate_hessian_basis_factorization_row_11_col_13
  exact certificate_hessian_basis_factorization_row_11_col_14

end RHClose.HomShellData167
