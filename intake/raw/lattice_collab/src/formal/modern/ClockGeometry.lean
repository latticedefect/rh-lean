import ClockAlgebra
import MetricCoordinates

namespace DesertOctavian

theorem leftRotate_pos_smul (a : ℝ) (ha : 0 < a) (x y : VecR) :
    leftRotate (a • x) y = leftRotate x y := by
  unfold leftRotate
  rw [normSq_smul, star_smul_left, Real.sqrt_mul (sq_nonneg a),
    Real.sqrt_sq_eq_abs, abs_of_pos ha, smul_smul]
  congr 1
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ (ne_of_gt ha), mul_one]

theorem weigh_normSq (v : VecR) : ‖weigh v‖ ^ 2 = normSq v := by
  rw [weigh_norm_sq]
  simp only [Fin.sum_univ_eight, clockWeight, normSq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem normSq_unweigh (v : ClockEuclidean) : normSq (unweigh v) = ‖v‖ ^ 2 := by
  rw [← weigh_normSq, weigh_unweigh]

noncomputable def leftRotateEquiv (x : VecR) (hx : 0 < normSq x) :
    VecR ≃ₗ[ℝ] VecR where
  toFun := leftRotate x
  invFun := leftRotate (octConj x)
  left_inv := fun y => leftRotate_inverse x y hx
  right_inv := fun y => leftRotate_inverse_right x y hx
  map_add' := by
    intro u v
    exact (leftRotateLinear x).map_add u v
  map_smul' := by
    intro c v
    exact (leftRotateLinear x).map_smul c v

noncomputable def clockLinearEquiv (x : VecR) (hx : 0 < normSq x) :
    ClockEuclidean ≃ₗ[ℝ] ClockEuclidean :=
  (coordinateEquiv.symm.trans (leftRotateEquiv x hx)).trans coordinateEquiv

theorem clockLinearEquiv_apply (x : VecR) (hx : 0 < normSq x)
    (v : ClockEuclidean) :
    clockLinearEquiv x hx v = weigh (leftRotate x (unweigh v)) := rfl

theorem clockLinearEquiv_norm (x : VecR) (hx : 0 < normSq x)
    (v : ClockEuclidean) : ‖clockLinearEquiv x hx v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [clockLinearEquiv_apply, weigh_normSq, leftRotate_norm x (unweigh v) hx,
    normSq_unweigh]

/-- The normalized ORIGINAL octavian left multiplication, transported to Euclidean S7. -/
noncomputable def clockRotation (x : VecR) (hx : 0 < normSq x) :
    ClockEuclidean ≃ₗᵢ[ℝ] ClockEuclidean where
  toLinearEquiv := clockLinearEquiv x hx
  norm_map' := clockLinearEquiv_norm x hx

theorem clockRotation_apply (x : VecR) (hx : 0 < normSq x)
    (v : ClockEuclidean) :
    clockRotation x hx v = weigh (leftRotate x (unweigh v)) := rfl

theorem clockRotation_symm_apply (x : VecR) (hx : 0 < normSq x)
    (v : ClockEuclidean) :
    (clockRotation x hx).symm v = weigh (leftRotate (octConj x) (unweigh v)) := rfl

theorem clockRotation_symm_eq (x : VecR) (hx : 0 < normSq x) :
    (clockRotation x hx).symm =
      clockRotation (octConj x) (by simpa only [normSq_octConj] using hx) := by
  ext v
  rfl

theorem clockRotation_pos_smul (a : ℝ) (ha : 0 < a) (x : VecR)
    (hx : 0 < normSq x) (hax : 0 < normSq (a • x)) :
    clockRotation (a • x) hax = clockRotation x hx := by
  ext v
  simp only [clockRotation_apply, leftRotate_pos_smul a ha]

theorem unweigh_clockRotation (x : VecR) (hx : 0 < normSq x)
    (v : ClockEuclidean) :
    unweigh (clockRotation x hx v) = leftRotate x (unweigh v) := by
  rw [clockRotation_apply, unweigh_weigh]

theorem clockRotation_preserves_sphere (x : VecR) (hx : 0 < normSq x)
    {v : ClockEuclidean} (hv : v ∈ Metric.sphere (0 : ClockEuclidean) 1) :
    clockRotation x hx v ∈ Metric.sphere (0 : ClockEuclidean) 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map] using hv

end DesertOctavian

#print axioms DesertOctavian.weigh_normSq
#print axioms DesertOctavian.leftRotateEquiv
#print axioms DesertOctavian.clockRotation
#print axioms DesertOctavian.clockRotation_symm_eq
#print axioms DesertOctavian.clockRotation_preserves_sphere
#print axioms DesertOctavian.leftRotate_pos_smul
#print axioms DesertOctavian.clockRotation_pos_smul
