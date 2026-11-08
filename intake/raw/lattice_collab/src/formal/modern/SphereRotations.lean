import SphereMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace DesertOctavian
open scoped BigOperators

/-- Rotation in the two indicated physical orthonormal coordinate directions. -/
noncomputable def coordinateRotate (i j : Fin 8) (t : ℝ)
    (x : ClockEuclidean) : ClockEuclidean :=
  WithLp.toLp 2 (fun k => if k = i then Real.cos t * x i - Real.sin t * x j
    else if k = j then Real.sin t * x i + Real.cos t * x j else x k)

theorem coordinateRotate_apply (i j k : Fin 8) (t : ℝ) (x : ClockEuclidean) :
    coordinateRotate i j t x k =
      if k = i then Real.cos t * x i - Real.sin t * x j
      else if k = j then Real.sin t * x i + Real.cos t * x j else x k := rfl

theorem coordinateRotate_zero (i j : Fin 8) (x : ClockEuclidean) :
    coordinateRotate i j 0 x = x := by
  ext k
  simp only [coordinateRotate_apply, Real.cos_zero, Real.sin_zero, one_mul, zero_mul,
    sub_zero, zero_add]
  split_ifs <;> simp_all

theorem coordinateRotate_inverse {i j : Fin 8} (hij : i ≠ j) (t : ℝ)
    (x : ClockEuclidean) : coordinateRotate i j (-t) (coordinateRotate i j t x) = x := by
  ext k
  by_cases hki : k = i
  · subst k
    simp [coordinateRotate_apply, hij.symm]
    linear_combination (x i) * (Real.sin_sq_add_cos_sq t)
  · by_cases hkj : k = j
    · subst k
      simp [coordinateRotate_apply, hij.symm]
      linear_combination (x j) * (Real.sin_sq_add_cos_sq t)
    · simp [coordinateRotate_apply, hki, hkj]

theorem coordinateRotate_norm {i j : Fin 8} (hij : i ≠ j) (t : ℝ)
    (x : ClockEuclidean) : ‖coordinateRotate i j t x‖ = ‖x‖ := by
  have hs : ∀ k : Fin 8, (coordinateRotate i j t x k)^2 =
      (x k)^2 + (if k = i then (Real.cos t*x i-Real.sin t*x j)^2-(x i)^2 else 0) +
      (if k = j then (Real.sin t*x i+Real.cos t*x j)^2-(x j)^2 else 0) := by
    intro k
    by_cases hki : k = i
    · subst k
      simp [coordinateRotate_apply, hij]
    · by_cases hkj : k = j
      · subst k
        simp [coordinateRotate_apply, hij.symm]
      · simp [coordinateRotate_apply, hki, hkj]
  have he : ‖coordinateRotate i j t x‖^2 = ‖x‖^2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    simp_rw [hs]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    nlinarith [Real.sin_sq_add_cos_sq t]
  nlinarith [norm_nonneg (coordinateRotate i j t x), norm_nonneg x]

noncomputable def coordinateRotation (i j : Fin 8) (hij : i ≠ j) (t : ℝ) :
    ClockEuclidean ≃ₗᵢ[ℝ] ClockEuclidean where
  toFun := coordinateRotate i j t
  invFun := coordinateRotate i j (-t)
  left_inv := coordinateRotate_inverse hij t
  right_inv x := by simpa only [neg_neg] using coordinateRotate_inverse hij (-t) x
  map_add' x y := by
    ext k
    simp only [coordinateRotate_apply, PiLp.add_apply]
    split_ifs <;> ring
  map_smul' a x := by
    ext k
    simp only [coordinateRotate_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  norm_map' := coordinateRotate_norm hij t

/-- The infinitesimal generator of the coordinate rotation. -/
noncomputable def coordinateGenerator (i j : Fin 8) (x : ClockEuclidean) : ClockEuclidean :=
  WithLp.toLp 2 (fun k => if k = i then -x j else if k = j then x i else 0)

theorem coordinateRotate_hasDerivAt (i j : Fin 8) (x : ClockEuclidean) (t : ℝ) :
    HasDerivAt (fun s => coordinateRotate i j s x)
      (WithLp.toLp 2 (fun k =>
        if k = i then -Real.sin t*x i-Real.cos t*x j
        else if k = j then Real.cos t*x i-Real.sin t*x j else 0)) t := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 8 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt
  apply hasDerivAt_pi.mpr
  intro k
  by_cases hki : k = i
  · simp only [if_pos hki]
    exact ((Real.hasDerivAt_cos t).mul_const (x i)).sub
      ((Real.hasDerivAt_sin t).mul_const (x j))
  · by_cases hkj : k = j
    · simp only [if_neg hki, if_pos hkj]
      convert ((Real.hasDerivAt_sin t).mul_const (x i)).add
        ((Real.hasDerivAt_cos t).mul_const (x j)) using 1
      ring
    · simp only [if_neg hki, if_neg hkj]
      exact hasDerivAt_const t (x k)

theorem coordinateRotate_hasDerivAt_zero (i j : Fin 8) (x : ClockEuclidean) :
    HasDerivAt (fun t => coordinateRotate i j t x) (coordinateGenerator i j x) 0 := by
  simpa only [coordinateGenerator, Real.sin_zero, Real.cos_zero, neg_zero, zero_mul,
    one_mul, zero_sub, sub_zero] using coordinateRotate_hasDerivAt i j x 0

theorem contDiff_coordinateRotate (i j : Fin 8) :
    ContDiff ℝ ⊤ (fun p : ℝ × ClockEuclidean => coordinateRotate i j p.1 p.2) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 8 => ℝ)).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro k
  split_ifs <;> fun_prop

theorem contDiff_coordinateGenerator (i j : Fin 8) :
    ContDiff ℝ ⊤ (coordinateGenerator i j) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 8 => ℝ)).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro k
  split_ifs <;> fun_prop

theorem coordinateRotate_hasDerivAt_generator {i j : Fin 8} (hij : i ≠ j)
    (x : ClockEuclidean) (t : ℝ) :
    HasDerivAt (fun s => coordinateRotate i j s x)
      (coordinateGenerator i j (coordinateRotate i j t x)) t := by
  convert coordinateRotate_hasDerivAt i j x t using 1
  ext k
  simp only [coordinateGenerator, WithLp.ofLp_toLp, coordinateRotate_apply]
  by_cases hki : k = i
  · subst k
    simp [hij.symm]
    ring
  · by_cases hkj : k = j
    · subst k
      simp [hij.symm]
    · simp [hki, hkj]

end DesertOctavian
