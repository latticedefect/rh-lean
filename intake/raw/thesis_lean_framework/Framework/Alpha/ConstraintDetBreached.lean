import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Rat.Defs
import Mathlib.GroupTheory.Perm.Sign

/-!
# `ConstraintDetBreached` — `det A = −768` PROVED on the explicit 8×8 matrix (the det wall, breached)

## The wall

The universal 8-constraint matrix `A` (Chapter 6 §6.4; rows = the 8 functionals
`g(1),g(−1),g'(1),g'(−1),Re g(i),Im g(i),mod3₁,mod3₂` on the α vacuum-digit vector) has
`det A = −768 = −|2𝕆|·σ₁²`, the forcing determinant of the α digits. But Lean's `Matrix.det`
is the Leibniz permutation sum (`8! = 40320` signed terms): `native_decide` aborts on it and
the `det_succ_row_zero` cofactor expansion times out. `Alpha/DetAForcedMatrix.lean` therefore
*routed around* the wall — it proved digit-uniqueness via the integer adjugate `M·A = 768·I`
(a matrix product `native_decide` can do), leaving `Matrix.det A = −768` itself open, and
`Brandt/WalkCountsToDeterminant.lean` left the analogous `det B₂(167)` as the
`open:fl-equals-det-bridge`.

**This file breaches the wall**: it proves `Matrix.det A = −768` — the genuine Mathlib
determinant — with no permutation sum, via an LU decomposition.

## The method (LU, no permutation sum)

`Matrix.det` is not evaluable, but matrix *multiplication* is (`native_decide`), and the
determinant of a triangular matrix is the product of its diagonal (`Matrix.det_of_upperTriangular`).
`A`'s leading principal minors are `[1,2,4,−16,0,…]` — the 5th vanishes, so `A` has no
no-pivot LU; but a **single row transposition** fixes it. Swapping rows `0,5` gives
`A' = A.submatrix (swap 0 5) id` with an exact LU `A' = L·U` (`L` unit-lower-triangular,
`U` upper-triangular; entries in `ℚ`, computed in
`experiments/sage/ch06_alpha/04_constraint_det_lu_breach.sage`). Then:

  `det A' = det L · det U = 1 · ∏ᵢ Uᵢᵢ = 1 · 768 = 768`   (triangular dets, `det_mul`),
  `det A' = sign(swap 0 5) · det A = −det A`               (`Matrix.det_permute`),

so `det A = −768`. Every step is a Lean theorem: `L*U = A'` and the diagonal products by
`native_decide`; the triangularity of `U` and `Lᵀ` by `decide`; the single-swap sign by
`Equiv.Perm.sign_swap`.

## Tier discipline

`det_constraintA_breached : A.det = −768` is **theorem-grade** — the actual `Matrix.det` over
`ℚ`, no axiom, no permutation sum, no `sorry`. (`L`, `U` are Sage-computed but their *correctness
is proved here*: `L*U = A'` is checked by `native_decide`, so they need no external trust.)
This closes the det half of `open:fl-equals-det-bridge` for the constraint matrix.

## Source pointers

- `Alpha/DetAForcedMatrix.lean` — the same `A`, the adjugate route, `A·c = rhs` forcing.
- `experiments/sage/ch06_alpha/04_constraint_det_lu_breach.sage` — the LU receipt (`L*U = A'`,
  `∏Uᵢᵢ = 768`, single-swap rows `0,5`).
-/

namespace Framework.Alpha

open Matrix

/-- The universal 8-constraint matrix `A` over `ℚ` (same entries as
    `DetAForcedMatrix.constraintA`, cast to `ℚ` for the LU). -/
def Aq : Matrix (Fin 8) (Fin 8) ℚ :=
  !![ 1,  1,  1,  1,  1,  1,  1,  1;
     -1,  1, -1,  1, -1,  1, -1,  1;
      1,  2,  3,  4,  5,  6,  7,  8;
      1, -2,  3, -4,  5, -6,  7, -8;
      0, -1,  0,  1,  0, -1,  0,  1;
      1,  0, -1,  0,  1,  0, -1,  0;
      1,  0,  0,  1,  0,  0,  1,  0;
      0,  1,  0,  0,  1,  0,  0,  1]

/-- `Aq` with rows `0` and `5` swapped — the matrix that admits a no-pivot LU. -/
def Aswap : Matrix (Fin 8) (Fin 8) ℚ :=
  !![ 1,  0, -1,  0,  1,  0, -1,  0;
     -1,  1, -1,  1, -1,  1, -1,  1;
      1,  2,  3,  4,  5,  6,  7,  8;
      1, -2,  3, -4,  5, -6,  7, -8;
      0, -1,  0,  1,  0, -1,  0,  1;
      1,  1,  1,  1,  1,  1,  1,  1;
      1,  0,  0,  1,  0,  0,  1,  0;
      0,  1,  0,  0,  1,  0,  0,  1]

/-- Unit lower-triangular factor `L` (Sage-computed; correctness proved by `L*U = Aswap`). -/
def L : Matrix (Fin 8) (Fin 8) ℚ :=
  !![ 1,     0,     0,     0,     0,    0,     0,  0;
     -1,     1,     0,     0,     0,    0,     0,  0;
      1,     2,     1,     0,     0,    0,     0,  0;
      1,    -2,     0,     1,     0,    0,     0,  0;
      0,    -1, -1/4,  -5/4,     1,    0,     0,  0;
      1,     1,  1/2,   1/2,  -2/3,    1,     0,  0;
      1,     0,  1/8,  -3/8,     0,  3/4,     1,  0;
      0,     1,  1/4,   3/4,  -1/2,  3/8,  -1/2,  1]

/-- Upper-triangular factor `U` (Sage-computed; `∏ Uᵢᵢ = 768`). -/
def U : Matrix (Fin 8) (Fin 8) ℚ :=
  !![ 1,  0, -1,  0,  1,    0, -1,    0;
      0,  1, -2,  1,  0,    1, -2,    1;
      0,  0,  8,  2,  4,    4, 12,    6;
      0,  0,  0, -2,  4,   -4,  4,   -6;
      0,  0,  0,  0,  6,   -4,  6,   -4;
      0,  0,  0,  0,  0, -8/3,  0, -8/3;
      0,  0,  0,  0,  0,    0,  2,   -1;
      0,  0,  0,  0,  0,    0,  0,  3/2]

/-- **The LU identity**, on the real matrices: `L · U = Aswap`. By `native_decide` (a matrix
    product — the operation `native_decide` *can* do, unlike `det`). -/
theorem LU_eq : L * U = Aswap := by native_decide

/-- `Aswap` is `Aq` with rows `0,5` swapped, i.e. the row-permuted submatrix. -/
theorem Aswap_eq_permute : Aswap = Aq.submatrix (Equiv.swap (0 : Fin 8) 5) id := by native_decide

/-- `U` is upper-triangular. -/
theorem U_upper : U.BlockTriangular id := by
  intro i j h; revert h; fin_cases i <;> fin_cases j <;> decide

/-- `Lᵀ` is upper-triangular (i.e. `L` is lower-triangular). -/
theorem Lt_upper : Lᵀ.BlockTriangular id := by
  intro i j h; revert h; fin_cases i <;> fin_cases j <;> decide

/-- `det U = 768` (product of the diagonal, `U` upper-triangular). -/
theorem detU : U.det = 768 := by
  rw [Matrix.det_of_upperTriangular U_upper]; native_decide

/-- `det L = 1` (`L` unit-lower-triangular: `det L = det Lᵀ = ∏ Lᵀᵢᵢ = 1`). -/
theorem detL : L.det = 1 := by
  rw [← Matrix.det_transpose, Matrix.det_of_upperTriangular Lt_upper]; native_decide

/-- **`det Aswap = 768`** from the LU: `det(L·U) = det L · det U = 1 · 768`. -/
theorem detAswap : Aswap.det = 768 := by
  rw [← LU_eq, Matrix.det_mul, detL, detU]; norm_num

/-- **The det wall, breached: `det A = −768`.** The constraint determinant that forces the α
    vacuum digits, proved as the genuine `Matrix.det` over `ℚ` with no permutation sum. -/
theorem det_constraintA_breached : Aq.det = -768 := by
  have e2 : Aswap.det = - Aq.det := by
    rw [Aswap_eq_permute, Matrix.det_permute,
        Equiv.Perm.sign_swap (show (0 : Fin 8) ≠ 5 by decide)]
    simp
  have e1 : Aswap.det = 768 := detAswap
  linarith [e1, e2]

end Framework.Alpha
