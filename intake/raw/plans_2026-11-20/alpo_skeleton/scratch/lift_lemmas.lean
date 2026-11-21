import Mathlib

open Matrix

theorem abs_det_le_prod_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ ∏ i, ‖(WithLp.toLp 2 (A i) : EuclideanSpace ℝ (Fin n))‖ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨finrank_euclideanSpace_fin⟩
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  set o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) := b.toBasis.orientation
  have h := o.abs_volumeForm_apply_le (fun i => (WithLp.toLp 2 (A i) : EuclideanSpace ℝ (Fin n)))
  rw [o.volumeForm_robust b rfl, Module.Basis.det_apply] at h
  convert h using 2
  rw [← Matrix.det_transpose]
  congr 1

noncomputable def rowNorm {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (i : Fin r) : ℝ := Real.sqrt (∑ j, ((A i j : ℝ)) ^ 2)

theorem abs_det_le_rowNorm {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) : |((A.det : ℤ) : ℝ)| ≤ ∏ i, rowNorm A i := by
  have h := abs_det_le_prod_norm (A.map fun x => (x : ℝ))
  rw [← Int.cast_det] at h
  convert h using 2 with i
  rw [EuclideanSpace.norm_eq]
  unfold rowNorm
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

theorem pow_sum_dvd_det {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (p : ℕ) (d : Fin r → ℕ)
    (h : ∀ i j, ((p ^ d i : ℕ) : ℤ) ∣ A i j) : ((p ^ ∑ i, d i : ℕ) : ℤ) ∣ A.det := by
  rw [Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  have e : ((p ^ ∑ i, d i : ℕ) : ℤ) = ∏ i, ((p ^ d (σ i) : ℕ) : ℤ) := by
    rw [Equiv.prod_comp σ (fun i => ((p ^ d i : ℕ) : ℤ))]
    push_cast
    rw [Finset.prod_pow_eq_pow_sum]
  rw [e, Units.smul_def]
  exact Dvd.dvd.mul_left (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => h (σ i) i) _

def gramZ {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ := A * A.transpose

theorem det_ne_zero_of_nearOrth {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (h : ∀ i, ∑ j ∈ Finset.univ.erase i, |((gramZ A i j : ℤ) : ℝ)| < |((gramZ A i i : ℤ) : ℝ)|) : A.det ≠ 0 := by
  have hG : ((gramZ A).map fun x => (x : ℝ)).det ≠ 0 :=
    det_ne_zero_of_sum_row_lt_diag (by simpa [Real.norm_eq_abs] using h)
  rw [← Int.cast_det] at hG
  intro h0
  apply hG
  unfold gramZ
  rw [Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, Int.cast_zero]

#print axioms abs_det_le_rowNorm
#print axioms pow_sum_dvd_det
#print axioms det_ne_zero_of_nearOrth
