import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered

/-!
# `GramWitness` — the finite (P) skeleton: factored form ⟹ norm-square

The Fischer/Gram exploration's lesson (2026-07-02, ledger): the PSD logic
of the packing proofs is never the hard part — a kernel exhibited as a
Gram matrix of a feature map is PSD in three lines, and Mathlib carries
the generic fact. The hard part is manufacturing the feature map, which
on our side is the map `T` (the theta lift). This module states the
FINITE shadow of the close's target: a window matrix with a factor
witness `M = Lᵀ·L` satisfies the norm-square identity
`xᵀMx = ‖Lx‖²` — `W = ‖Tg‖²` in matrix coordinates — and is PSD.
Receipt 123 exhibits the witness on every fixed family (the certified
Cholesky factor, frozen across levels); receipt-grade numerics stay
Sage-side until the D11 kernel-certificate program runs.

Chain position: theta lift → feature map (`L`'s columns) → this module →
`CloseTarget.NormIdentityExists` → `rh_of_norm_identity`.
Statements fixed by the ledger; fillers may not alter them.
-/

namespace ClassicalRH.Confluence.GramWitness

open Matrix

/-- **The finite norm-square identity**: if `M = Lᵀ·L` then the quadratic
form of `M` is a sum of squares — `xᵀMx = Σᵢ (Lx)ᵢ²`. This is
`W(g) = ‖Tg‖²` in matrix coordinates: the columns of `L` are the feature
map, the form is the Gram. -/
theorem quadform_eq_sum_sq_of_factor {n m : ℕ}
    (L : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ ((Lᵀ * L) *ᵥ x) = ∑ i, ((L *ᵥ x) i) ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp [dotProduct, sq]

/-- **Factored ⟹ PSD** (squares are not negative, matrix form):
`Lᵀ·L` is positive semidefinite. -/
theorem posSemidef_of_factor {n m : ℕ} (L : Matrix (Fin m) (Fin n) ℝ) :
    (Lᵀ * L).PosSemidef := by
  exact Matrix.posSemidef_conjTranspose_mul_self L

/-- **The finite (P) statement**: a form that ADMITS a factor witness is
nonnegative on every vector — the finite shadow of `NormIdentityExists`.
The open mathematics is producing the witness for the window forms
uniformly in the level (the map `T`); on every FIXED family the witness
exists and is the certified Cholesky factor (receipt 123: frozen exactly
across levels x = 5, 8, 13, 30). -/
theorem quadform_nonneg_of_factor_witness {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ)
    (h : ∃ m : ℕ, ∃ L : Matrix (Fin m) (Fin n) ℝ, M = Lᵀ * L)
    (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  obtain ⟨m, L, hM⟩ := h
  subst hM
  rw [quadform_eq_sum_sq_of_factor]
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

end ClassicalRH.Confluence.GramWitness
