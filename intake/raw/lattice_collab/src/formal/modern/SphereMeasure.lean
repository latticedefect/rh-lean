import ClockGeometry

/-! Concrete sphere measure and exact shell-return identities.
No asymptotic amplitude estimate is assumed or asserted here. -/
namespace DesertOctavian
open MeasureTheory
open scoped ENNReal NNReal

abbrev ClockSphere := Metric.sphere (0 : ClockEuclidean) 1

noncomputable def sphereRawMeasure : Measure ClockSphere :=
  (volume : Measure ClockEuclidean).toSphere

instance : IsFiniteMeasure sphereRawMeasure := by
  unfold sphereRawMeasure
  infer_instance

theorem sphereRawMeasure_ne_zero : sphereRawMeasure ≠ 0 := by
  exact Measure.toSphere_ne_zero volume

noncomputable def sphereMeasure : Measure ClockSphere :=
  (sphereRawMeasure Set.univ)⁻¹ • sphereRawMeasure

instance : IsProbabilityMeasure sphereMeasure := by
  constructor
  rw [sphereMeasure, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (fun h => sphereRawMeasure_ne_zero (Measure.measure_univ_eq_zero.mp h))
    (measure_ne_top _ _)

noncomputable def sphereRotation (R : ClockEuclidean ≃ₗᵢ[ℝ] ClockEuclidean) :
    ClockSphere ≃ₜ ClockSphere where
  toFun y := ⟨R y, by simpa only [Metric.mem_sphere, dist_zero_right, R.norm_map] using y.property⟩
  invFun y := ⟨R.symm y, by simpa only [Metric.mem_sphere, dist_zero_right, R.symm.norm_map] using y.property⟩
  left_inv y := by apply Subtype.ext; simp
  right_inv y := by apply Subtype.ext; simp
  continuous_toFun := (R.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (R.symm.continuous.comp continuous_subtype_val).subtype_mk _

open scoped Pointwise

theorem sphereRotation_cone_preimage
    (R : ClockEuclidean ≃ₗᵢ[ℝ] ClockEuclidean) (s : Set ClockSphere) :
    Set.Ioo (0:ℝ) 1 • (Subtype.val '' (sphereRotation R ⁻¹' s)) =
      R ⁻¹' (Set.Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
  ext y
  constructor
  · rintro ⟨a, ha, z, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨a, ha, R u, ⟨sphereRotation R u, hu, rfl⟩, (R.map_smul a u).symm⟩
  · rintro ⟨a, ha, z, ⟨u, hu, rfl⟩, heq⟩
    refine ⟨a, ha, R.symm u, ⟨sphereRotation R.symm u, ?_, rfl⟩, ?_⟩
    · simpa [sphereRotation] using hu
    · have := congrArg R.symm heq
      simpa using this

theorem sphereRotation_raw_measurePreserving
    (R : ClockEuclidean ≃ₗᵢ[ℝ] ClockEuclidean) :
    MeasurePreserving (sphereRotation R) sphereRawMeasure sphereRawMeasure := by
  refine ⟨(sphereRotation R).measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (sphereRotation R).measurable hs]
  unfold sphereRawMeasure
  rw [Measure.toSphere_apply' _ ((sphereRotation R).measurable hs),
    Measure.toSphere_apply' _ hs, sphereRotation_cone_preimage]
  congr 1
  calc
    volume (R ⁻¹' (Set.Ioo (0:ℝ) 1 • Subtype.val '' s)) =
        (Measure.map R volume) (Set.Ioo (0:ℝ) 1 • Subtype.val '' s) :=
      (R.toHomeomorph.measurableEmbedding.map_apply volume _).symm
    _ = _ := by rw [R.measurePreserving.map_eq]

theorem sphereRotation_measurePreserving
    (R : ClockEuclidean ≃ₗᵢ[ℝ] ClockEuclidean) :
    MeasurePreserving (sphereRotation R) sphereMeasure sphereMeasure := by
  exact (sphereRotation_raw_measurePreserving R).smul_measure _


@[simp] theorem sphereRotation_symm_apply
    (R : ClockEuclidean ≃ₗᵢ[ℝ] ClockEuclidean) (y : ClockSphere) :
    sphereRotation R.symm (sphereRotation R y) = y := by
  apply Subtype.ext
  exact R.symm_apply_apply y

@[simp] theorem sphereRotation_apply_symm
    (R : ClockEuclidean ≃ₗᵢ[ℝ] ClockEuclidean) (y : ClockSphere) :
    sphereRotation R (sphereRotation R.symm y) = y := by
  apply Subtype.ext
  exact R.apply_symm_apply y

noncomputable def phaseClock (Q : ClockSphere → ℝ) (t : ℝ) (y : ClockSphere) : ℂ :=
  Complex.exp (Complex.I * ((-(t/8)*Real.log (Q y) : ℝ) : ℂ))

@[simp] theorem phaseClock_norm (Q : ClockSphere → ℝ) (t : ℝ) (y : ClockSphere) :
    ‖phaseClock Q t y‖ = 1 := by
  simp [phaseClock, Complex.norm_exp]

theorem phaseClock_measurable {Q : ClockSphere → ℝ} (hQ : Measurable Q) (t : ℝ) :
    Measurable (phaseClock Q t) := by
  unfold phaseClock
  exact Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.measurable_ofReal.comp
      (measurable_const.mul (Real.measurable_log.comp hQ))))

theorem integrable_of_norm_le_one {f : ClockSphere → ℂ} (hf : Measurable f)
    (hn : ∀ y, ‖f y‖ ≤ 1) : Integrable f sphereMeasure := by
  exact (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hn)

theorem phaseClock_integrable {Q : ClockSphere → ℝ} (hQ : Measurable Q) (t : ℝ) :
    Integrable (phaseClock Q t) sphereMeasure :=
  integrable_of_norm_le_one (phaseClock_measurable hQ t) (fun y => by simp)

theorem rotation_correlation_change
    (R : ClockEuclidean ≃ₗᵢ[ℝ] ClockEuclidean) (f g : ClockSphere → ℂ) :
    (∫ y, (starRingEnd ℂ) (f y) * g (sphereRotation R y) ∂sphereMeasure) =
      ∫ y, (starRingEnd ℂ) (f (sphereRotation R.symm y)) * g y ∂sphereMeasure := by
  have h := (sphereRotation_measurePreserving R).integral_comp
    (sphereRotation R).measurableEmbedding
    (fun y => (starRingEnd ℂ) (f (sphereRotation R.symm y)) * g y)
  simpa only [sphereRotation_symm_apply] using h


noncomputable def sphereFieldNorm (y : ClockSphere) : ℝ :=
  fieldNormPoly (unweigh y)

noncomputable def sphereClock (t : ℝ) : ClockSphere → ℂ := phaseClock sphereFieldNorm t

theorem sphereFieldNorm_continuous : Continuous sphereFieldNorm := by
  unfold sphereFieldNorm fieldNormPoly normSq cm2 cm3 cm6 unweigh
  fun_prop

theorem sphereClock_measurable (t : ℝ) : Measurable (sphereClock t) :=
  phaseClock_measurable sphereFieldNorm_continuous.measurable t

@[simp] theorem sphereClock_norm (t : ℝ) (y : ClockSphere) : ‖sphereClock t y‖ = 1 :=
  phaseClock_norm sphereFieldNorm t y

theorem sphereClock_integrable (t : ℝ) : Integrable (sphereClock t) sphereMeasure :=
  phaseClock_integrable sphereFieldNorm_continuous.measurable t

end DesertOctavian

#print axioms DesertOctavian.sphereRotation_measurePreserving
#print axioms DesertOctavian.sphereClock_integrable
