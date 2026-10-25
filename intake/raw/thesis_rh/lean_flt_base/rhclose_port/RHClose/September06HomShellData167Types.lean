/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Shared types and ambient norm for the generated p = 167 Hom data. -/

namespace RHClose.HomShellData167

open Matrix

abbrev ClassIndex := Fin 15
abbrev Coordinate := Fin 4

/-- Diagonal coefficients of the ambient reduced norm. -/
def normWeight : Coordinate → ℤ := ![1, 1, 167, 167]

/-- Ambient reduced norm for quaternion invariants `(-1, -167)`. -/
def normDiagonal : Matrix Coordinate Coordinate ℤ :=
  Matrix.diagonal normWeight

end RHClose.HomShellData167
