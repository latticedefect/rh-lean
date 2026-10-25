import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Rat.Defs
import Mathlib.GroupTheory.Perm.Sign

/-!
# `BrandtDet197` — `det B₂(197) = 156` PROVED as genuine `Matrix.det` (LU, no permutation sum)

The 17×17 Brandt matrix `B₂(197)` has `det = 156` (Sage). Lean's `Matrix.det` is the `17!`-term
Leibniz sum, unevaluable by `native_decide` (the det wall; `Brandt/WalkCountsToDeterminant.lean`
left this as `open:fl-equals-det-bridge`). Breached via LU: the row-permuted matrix
`B197perm = B.submatrix σ id` (σ a product of 9 transpositions) has the exact no-pivot LU
`B197perm = L·U`, so `det B197perm = det L · det U = 1 · ∏Uᵢᵢ = -156`, and
`det B = sign σ · det B197perm = 156` (`Matrix.det_permute`). Lean does only a matrix product
(`L·U`, `native_decide`), two triangular-diagonal products, and the permutation sign — never the
`17!` sum. Sage receipt: `experiments/sage/ch06_alpha/05_brandt_dets_lu_breach.sage`.

`det_B197_breached : B197q.det = 156` is theorem-grade (genuine `Matrix.det` over ℚ, no axiom),
closing `det B₂(197)` of `open:fl-equals-det-bridge`. `|det B₂(167)| = 27 = n_c³`;
`det B(349)/det B(197) = 48/156 = 4/13 = sin²θ₁₂` (PMNS, `Brandt/PMNSAngle.lean`).
-/

namespace Framework.Brandt

open Matrix

/-- `B₂(197)` over ℚ. -/
def B197q : Matrix (Fin 17) (Fin 17) ℚ :=
  !![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0;
       0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0;
       0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0;
       0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0;
       0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0;
       0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1;
       0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0]

/-- `B₂(197)` with rows permuted by σ (admits a no-pivot LU). -/
def B197perm : Matrix (Fin 17) (Fin 17) ℚ :=
  !![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0;
       0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0;
       0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0;
       0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0;
       0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1]

/-- Unit lower-triangular factor. -/
def L197 : Matrix (Fin 17) (Fin 17) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       1, 1, 0, -1/2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 1, 1/2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 1, 1/2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, -1, 1/2, 0, 1/2, -1/3, 1/3, 1/3, 1, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0, -2/3, -1/3, -1/3, 1, 2/3, 1, 0, 0, 0, 0, 0;
       0, 0, 0, 1/2, 0, -1/2, 1/3, 2/3, -1/3, 0, -2/3, -1/2, 1, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
       0, -1, 1, 0, 0, 0, 2/3, 1/3, -2/3, 0, 2/3, 1/2, 1, 2/9, 1, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2/3, -1/2, 1, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1/3, 1/2, 1, -2/9, 1, -7/13, 1]

/-- Upper-triangular factor. -/
def U197 : Matrix (Fin 17) (Fin 17) ℚ :=
  !![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, -1, -1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, -1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 2, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 1, -1/2, 3/2, 1/2, 1/2, 0, 0, 0, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 0, -3/2, 1/2, -1/2, 0, 0, -1/2, 0, 1, 0, -1/2, 0;
       0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, -1, 0, 1, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 1, 0, -1, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1/3, 2/3, 0, 1/3, 0, -2/3, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, -2, 0, 3, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 5/3, 1, -5/3, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1/6, 3/2, 5/6, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -8/3, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -13/3, 0;
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- The row permutation σ (product of 9 transpositions). -/
def σ197 : Equiv.Perm (Fin 17) := Equiv.swap (2 : Fin 17) 3 * Equiv.swap (3 : Fin 17) 6 * Equiv.swap (4 : Fin 17) 6 * Equiv.swap (5 : Fin 17) 10 * Equiv.swap (6 : Fin 17) 9 * Equiv.swap (7 : Fin 17) 11 * Equiv.swap (8 : Fin 17) 12 * Equiv.swap (10 : Fin 17) 14 * Equiv.swap (13 : Fin 17) 16

theorem hLU197 : L197 * U197 = B197perm := by native_decide

theorem hperm197 : B197q.submatrix σ197 id = B197perm := by native_decide

theorem hUaux197 : ∀ i j : Fin 17, (id j : Fin 17) < id i → U197 i j = 0 := by native_decide
theorem hUtri197 : (U197).BlockTriangular id := by intro i j h; exact hUaux197 i j h

theorem hLtaux197 : ∀ i j : Fin 17, (id j : Fin 17) < id i → (L197)ᵀ i j = 0 := by native_decide
theorem hLttri197 : ((L197)ᵀ).BlockTriangular id := by intro i j h; exact hLtaux197 i j h

theorem detU197 : (U197).det = -156 := by
  rw [Matrix.det_of_upperTriangular hUtri197]; native_decide
theorem detL197 : (L197).det = 1 := by
  rw [← Matrix.det_transpose, Matrix.det_of_upperTriangular hLttri197]; native_decide

theorem detBperm197 : (B197perm).det = -156 := by
  rw [← hLU197, Matrix.det_mul, detL197, detU197]; norm_num

theorem signσ197 : Equiv.Perm.sign σ197 = (-1 : ℤˣ) := by native_decide

/-- **Det wall breached: `det B₂(197) = 156`** (genuine `Matrix.det`, no permutation sum). -/
theorem det_B197_breached : (B197q).det = 156 := by
  have e := Matrix.det_permute σ197 (B197q)
  rw [hperm197, detBperm197, signσ197] at e
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at e
  linarith [e]

end Framework.Brandt
