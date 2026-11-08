import SphereIntegration
import PhaseDifferential

namespace DesertOctavian
open scoped BigOperators
open MeasureTheory

/-- An antisymmetric coordinate tangent direction, including zero on the diagonal. -/
noncomputable def coordinateTangent (i j : Fin 8) (x : ClockEuclidean) : ClockEuclidean :=
  EuclideanSpace.single j (x i) - EuclideanSpace.single i (x j)

theorem coordinateTangent_eq_generator {i j : Fin 8} (hij : i ≠ j)
    (x : ClockEuclidean) : coordinateTangent i j x = coordinateGenerator i j x := by
  ext k
  simp only [coordinateTangent, PiLp.sub_apply, EuclideanSpace.single_apply,
    coordinateGenerator, WithLp.ofLp_toLp]
  by_cases hki : k = i
  · subst k
    simp [hij]
  · by_cases hkj : k = j
    · subst k
      simp [hij.symm]
    · simp [hki, hkj]

@[simp] theorem coordinateTangent_self (i : Fin 8) (x : ClockEuclidean) :
    coordinateTangent i i x = 0 := by simp [coordinateTangent]

theorem contDiff_coordinateTangent (i j : Fin 8) : ContDiff ℝ ⊤ (coordinateTangent i j) := by
  change ContDiff ℝ ⊤ (fun x => coordinateTangent i j x)
  by_cases hij : i = j
  · subst j
    simpa only [coordinateTangent_self] using
      (contDiff_const : ContDiff ℝ ⊤ (fun _ : ClockEuclidean => (0:ClockEuclidean)))
  · simpa only [coordinateTangent_eq_generator hij] using contDiff_coordinateGenerator i j

noncomputable def tangentDeriv (i j : Fin 8) (f : ClockEuclidean → ℂ)
    (x : ClockEuclidean) : ℂ := fderiv ℝ f x (coordinateTangent i j x)

theorem continuous_tangentDeriv (i j : Fin 8) {f : ClockEuclidean → ℂ}
    (hf : ContDiff ℝ 1 f) : Continuous (tangentDeriv i j f) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply (contDiff_coordinateTangent i j).continuous

theorem tangentDeriv_eq_rotationDeriv {i j : Fin 8} (hij : i ≠ j)
    (f : ClockEuclidean → ℂ) (x : ClockEuclidean) :
    tangentDeriv i j f x = rotationDeriv i j f x := by
  simp only [tangentDeriv, coordinateTangent_eq_generator hij, rotationDeriv]

theorem sphere_tangent_integration_by_parts (i j : Fin 8)
    {f g : ClockEuclidean → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    (∫ y : ClockSphere, f y * tangentDeriv i j g y ∂sphereMeasure) =
      -(∫ y : ClockSphere, tangentDeriv i j f y * g y ∂sphereMeasure) := by
  by_cases hij : i = j
  · subst j
    simp [tangentDeriv]
  · simp_rw [tangentDeriv_eq_rotationDeriv hij]
    exact sphere_rotation_integration_by_parts hij hf hg

theorem integral_tangentDeriv_eq_zero (i j : Fin 8)
    {f : ClockEuclidean → ℂ} (hf : ContDiff ℝ 1 f) :
    (∫ y : ClockSphere, tangentDeriv i j f y ∂sphereMeasure) = 0 := by
  by_cases hij : i = j
  · subst j
    simp [tangentDeriv]
  · simp_rw [tangentDeriv_eq_rotationDeriv hij]
    exact integral_rotationDeriv_eq_zero hij hf

theorem coordinateTangent_frame (x v : ClockEuclidean) :
    (∑ i : Fin 8, ∑ j : Fin 8,
      (x i * v j - x j * v i) • coordinateTangent i j x) =
      (2 * ‖x‖^2) • v - (2 * inner ℝ x v) • x := by
  ext k
  change (EuclideanSpace.proj k) (∑ i : Fin 8, ∑ j : Fin 8,
    (x i * v j - x j * v i) • coordinateTangent i j x) = _
  simp only [map_sum, map_smul]
  change (∑ i : Fin 8, ∑ j : Fin 8,
    (x i * v j - x j * v i) * (coordinateTangent i j x k)) = _
  simp only [coordinateTangent, PiLp.sub_apply, PiLp.smul_apply,
    EuclideanSpace.single_apply, smul_eq_mul]
  simp_rw [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp_rw [Finset.sum_ite_irrel]
  simp only [Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp_rw [sub_mul, ← Finset.sum_sub_distrib]
  simp only [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  simp_rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem coordinateTangent_frame_sphere (y : ClockSphere) (v : ClockEuclidean)
    (hv : inner ℝ y.val v = 0) :
    (∑ i : Fin 8, ∑ j : Fin 8,
      (y.val i * v j - y.val j * v i) • coordinateTangent i j y.val) = (2:ℝ) • v := by
  have hy : ‖y.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using y.property
  rw [coordinateTangent_frame, hy, hv]
  simp

theorem coordinateTangent_frame_crossGradient (n : ℕ)
    (k l : VecZ) (y : ClockSphere) :
    (∑ i : Fin 8, ∑ j : Fin 8,
      (y.val i * orthonormalClockCrossGradientVector n k l y.val j -
        y.val j * orthonormalClockCrossGradientVector n k l y.val i) •
        coordinateTangent i j y.val) =
      (2:ℝ) • orthonormalClockCrossGradientVector n k l y.val := by
  apply coordinateTangent_frame_sphere
  exact orthonormalClockCrossGradient_inner_radial n k l y.val

end DesertOctavian
