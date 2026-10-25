import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Rat.Defs
import Mathlib.GroupTheory.Perm.Sign

/-!
# `BrandtDet167` — `det B₂(167) = -27` PROVED as genuine `Matrix.det` (LU, no permutation sum)

The 15×15 Brandt matrix `B₂(167)` has `det = -27` (Sage). Lean's `Matrix.det` is the `15!`-term
Leibniz sum, unevaluable by `native_decide` (the det wall; `Brandt/WalkCountsToDeterminant.lean`
left this as `open:fl-equals-det-bridge`). Breached via LU: the row-permuted matrix
`B167perm = B.submatrix σ id` (σ a product of 8 transpositions) has the exact no-pivot LU
`B167perm = L·U`, so `det B167perm = det L · det U = 1 · ∏Uᵢᵢ = -27`, and
`det B = sign σ · det B167perm = -27` (`Matrix.det_permute`). Lean does only a matrix product
(`L·U`, `native_decide`), two triangular-diagonal products, and the permutation sign — never the
`15!` sum. Sage receipt: `experiments/sage/ch06_alpha/05_brandt_dets_lu_breach.sage`.

`det_B167_breached : B167q.det = -27` is theorem-grade (genuine `Matrix.det` over ℚ, no axiom),
closing `det B₂(167)` of `open:fl-equals-det-bridge`. `|det B₂(167)| = 27 = n_c³`;
`det B(349)/det B(197) = 48/156 = 4/13 = sin²θ₁₂` (PMNS, `Brandt/PMNSAngle.lean`).
-/

namespace Framework.Brandt

open Matrix

/-- `B₂(167)` over ℚ. -/
def B167q : Matrix (Fin 15) (Fin 15) ℚ :=
  !![1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0;
       0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0;
       0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0;
       0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0;
       0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1;
       0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1]

/-- `B₂(167)` with rows permuted by σ (admits a no-pivot LU). -/
def B167perm : Matrix (Fin 15) (Fin 15) ℚ :=
  !![1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
       0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1;
       0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0;
       0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0;
       0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0;
       0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1;
       0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0]

/-- Unit lower-triangular factor. -/
def L167 : Matrix (Fin 15) (Fin 15) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, -1/2, 1/6, 1/2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 1, 1/2, -1, 1, 1, 0, 0, 0, 0, 0, 0;
       0, -1/2, 1/6, 1/2, 0, -1/2, 0, 0, -1/5, 1, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 1, 1/2, 0, 0, 1/5, -2/7, 1, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 5/7, 0, 1, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 1, 4/5, 2/7, 0, 2/5, 1, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2/5, 1, 1, 0;
       0, 0, 1/3, 0, 0, 0, 0, 0, 0, 0, 1, 2/5, -1/4, 0, 1]

/-- Upper-triangular factor. -/
def U167 : Matrix (Fin 15) (Fin 15) ℚ :=
  !![1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, -2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 1, -1/2, 1, 0, -1/2, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1;
       0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 5/2, -1/2, 0, 0, 0, 2, -1/2;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 7/5, 0, 1, 0, 2/5, 2/5;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2/7, 0, -2/7, -2/7;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5/7, 2, -2/7, -2/7;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4/5, -8/5, 7/5;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3/4]

/-- The row permutation σ (product of 8 transpositions). -/
def σ167 : Equiv.Perm (Fin 15) := Equiv.swap (2 : Fin 15) 11 * Equiv.swap (3 : Fin 15) 4 * Equiv.swap (5 : Fin 15) 10 * Equiv.swap (6 : Fin 15) 7 * Equiv.swap (9 : Fin 15) 11 * Equiv.swap (11 : Fin 15) 12 * Equiv.swap (12 : Fin 15) 13 * Equiv.swap (13 : Fin 15) 14

theorem hLU167 : L167 * U167 = B167perm := by native_decide

theorem hperm167 : B167q.submatrix σ167 id = B167perm := by native_decide

theorem hUaux167 : ∀ i j : Fin 15, (id j : Fin 15) < id i → U167 i j = 0 := by native_decide
theorem hUtri167 : (U167).BlockTriangular id := by intro i j h; exact hUaux167 i j h

theorem hLtaux167 : ∀ i j : Fin 15, (id j : Fin 15) < id i → (L167)ᵀ i j = 0 := by native_decide
theorem hLttri167 : ((L167)ᵀ).BlockTriangular id := by intro i j h; exact hLtaux167 i j h

theorem detU167 : (U167).det = -27 := by
  rw [Matrix.det_of_upperTriangular hUtri167]; native_decide
theorem detL167 : (L167).det = 1 := by
  rw [← Matrix.det_transpose, Matrix.det_of_upperTriangular hLttri167]; native_decide

theorem detBperm167 : (B167perm).det = -27 := by
  rw [← hLU167, Matrix.det_mul, detL167, detU167]; norm_num

theorem signσ167 : Equiv.Perm.sign σ167 = (1 : ℤˣ) := by native_decide

/-- **Det wall breached: `det B₂(167) = -27`** (genuine `Matrix.det`, no permutation sum). -/
theorem det_B167_breached : (B167q).det = -27 := by
  have e := Matrix.det_permute σ167 (B167q)
  rw [hperm167, detBperm167, signσ167] at e
  simp only [Units.val_one, Int.cast_one, one_mul] at e
  linarith [e]

end Framework.Brandt
