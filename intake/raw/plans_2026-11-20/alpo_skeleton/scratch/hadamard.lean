import Mathlib

open Matrix

theorem hadamard_rows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ ∏ i, ‖(WithLp.toLp 2 (A i) : EuclideanSpace ℝ (Fin n))‖ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨finrank_euclideanSpace_fin⟩
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  set o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) := b.toBasis.orientation
  have h := o.abs_volumeForm_apply_le (fun i => (WithLp.toLp 2 (A i) : EuclideanSpace ℝ (Fin n)))
  rw [o.volumeForm_robust b rfl, Module.Basis.det_apply] at h
  convert h using 2
  rw [← Matrix.det_transpose]
  congr 1

#print axioms hadamard_rows
