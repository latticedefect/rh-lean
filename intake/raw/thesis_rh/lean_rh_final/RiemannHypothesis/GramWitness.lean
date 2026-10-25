import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered

/-! # `GramWitness` — the finite (P) skeleton: factored form ⟹ norm-square
Ported from 428's Confluence/GramWitness.lean (kernel-checked there).
Chain position: theta lift → feature map (L's columns) → this module →
Target.NormIdentityExists → rh_of_norm_identity. -/

namespace RiemannHypothesis.GramWitness

open Matrix

/-- **The finite norm-square identity**: if `M = Lᵀ·L` then the quadratic
form of `M` is a sum of squares — `xᵀMx = Σᵢ (Lx)ᵢ²`. -/
theorem quadform_eq_sum_sq_of_factor {n m : ℕ}
    (L : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ ((Lᵀ * L) *ᵥ x) = ∑ i, ((L *ᵥ x) i) ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp [dotProduct, sq]

/-- **Factored ⟹ PSD**: `Lᵀ·L` is positive semidefinite. -/
theorem posSemidef_of_factor {n m : ℕ} (L : Matrix (Fin m) (Fin n) ℝ) :
    (Lᵀ * L).PosSemidef := by
  exact Matrix.posSemidef_conjTranspose_mul_self L

/-- **The finite (P) statement**: a form admitting a factor witness is
nonnegative on every vector. -/
theorem quadform_nonneg_of_factor_witness {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ)
    (h : ∃ m : ℕ, ∃ L : Matrix (Fin m) (Fin n) ℝ, M = Lᵀ * L)
    (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  obtain ⟨m, L, hM⟩ := h
  subst hM
  rw [quadform_eq_sum_sq_of_factor]
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

end RiemannHypothesis.GramWitness
