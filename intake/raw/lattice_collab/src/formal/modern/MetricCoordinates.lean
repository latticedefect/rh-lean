import OctavianTypes

namespace DesertOctavian

abbrev ClockEuclidean := EuclideanSpace ℝ (Fin 8)

def clockWeight : Fin 8 → ℝ := ![1, 2, 3, 6, 1, 2, 3, 6]

theorem clockWeight_pos (i : Fin 8) : 0 < clockWeight i := by
  fin_cases i <;> norm_num [clockWeight]

noncomputable def weigh (v : VecR) : ClockEuclidean :=
  WithLp.toLp 2 (fun i => Real.sqrt (clockWeight i) * v i)

noncomputable def unweigh (v : ClockEuclidean) : VecR :=
  fun i => v i / Real.sqrt (clockWeight i)

@[simp] theorem weigh_apply (v : VecR) (i : Fin 8) :
    weigh v i = Real.sqrt (clockWeight i) * v i := rfl

@[simp] theorem unweigh_apply (v : ClockEuclidean) (i : Fin 8) :
    unweigh v i = v i / Real.sqrt (clockWeight i) := rfl

@[simp] theorem unweigh_weigh (v : VecR) : unweigh (weigh v) = v := by
  funext i
  simp only [unweigh_apply, weigh_apply]
  have h : Real.sqrt (clockWeight i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (clockWeight_pos i))
  field_simp

@[simp] theorem weigh_unweigh (v : ClockEuclidean) : weigh (unweigh v) = v := by
  ext i
  simp only [weigh_apply, unweigh_apply]
  have h : Real.sqrt (clockWeight i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (clockWeight_pos i))
  field_simp

noncomputable def coordinateEquiv : VecR ≃ₗ[ℝ] ClockEuclidean where
  toFun := weigh
  invFun := unweigh
  left_inv := unweigh_weigh
  right_inv := weigh_unweigh
  map_add' := by
    intro u v
    ext i
    simp [weigh, mul_add]
  map_smul' := by
    intro c v
    ext i
    simp [weigh, mul_left_comm]

theorem weigh_norm_sq (v : VecR) :
    ‖weigh v‖ ^ 2 = ∑ i, clockWeight i * (v i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  simp only [weigh_apply, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (clockWeight_pos i).le]

theorem coordinateEquiv_apply (v : VecR) : coordinateEquiv v = weigh v := rfl
theorem coordinateEquiv_symm_apply (v : ClockEuclidean) :
    coordinateEquiv.symm v = unweigh v := rfl

end DesertOctavian

#print axioms DesertOctavian.coordinateEquiv
#print axioms DesertOctavian.weigh_norm_sq
