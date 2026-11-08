import SphereMeasure
import CollisionNormalization
import PhysicalLifts

/-!
The finite collision count is exactly collision of the actual continuous
sphere field-norm profiles, both pointwise and almost everywhere.
-/
namespace DesertOctavian
open MeasureTheory
open scoped ENNReal NNReal

noncomputable def sphereRotationProfile
    (R : ClockEuclidean ≃ₗᵢ[ℝ] ClockEuclidean) : ClockSphere → ℝ :=
  fun y => sphereFieldNorm (sphereRotation R y)

noncomputable def euclideanFieldProfile
    (R : ClockEuclidean ≃ₗᵢ[ℝ] ClockEuclidean) (v : ClockEuclidean) : ℝ :=
  fieldNormPoly (unweigh (R v))

theorem unweigh_smul (a : ℝ) (v : ClockEuclidean) :
    unweigh (a • v) = a • unweigh v :=
  coordinateEquiv.symm.map_smul a v

theorem euclideanFieldProfile_smul
    (R : ClockEuclidean ≃ₗᵢ[ℝ] ClockEuclidean) (a : ℝ) (v : ClockEuclidean) :
    euclideanFieldProfile R (a • v) = a^8 * euclideanFieldProfile R v := by
  unfold euclideanFieldProfile
  rw [R.map_smul, unweigh_smul, fieldNormPoly_smul]

/-- Degree-eight homogeneity extends equality on the unit sphere to the full cone. -/
theorem homogeneous_eight_eq_of_sphere_eq (f g : ClockEuclidean → ℝ)
    (hf : ∀ (a : ℝ) v, f (a • v) = a^8*f v)
    (hg : ∀ (a : ℝ) v, g (a • v) = a^8*g v)
    (h : ∀ y : ClockSphere, f y = g y) : f = g := by
  funext v
  by_cases hv : v = 0
  · subst v
    have hf0 := hf 0 0
    have hg0 := hg 0 0
    simp only [zero_smul, zero_pow (by decide : (8 : ℕ) ≠ 0), zero_mul] at hf0 hg0
    exact hf0.trans hg0.symm
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hy : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg v), inv_mul_cancel₀ hn]
    let y : ClockSphere := ⟨(‖v‖⁻¹ : ℝ) • v, by
      simpa only [Metric.mem_sphere, dist_zero_right] using hy⟩
    have hrecover : ‖v‖ • (y : ClockEuclidean) = v := by
      change ‖v‖ • ((‖v‖⁻¹ : ℝ) • v) = v
      rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    calc
      f v = f (‖v‖ • (y : ClockEuclidean)) := congrArg f hrecover.symm
      _ = ‖v‖^8*f y := hf _ _
      _ = ‖v‖^8*g y := congrArg (fun x : ℝ => ‖v‖^8*x) (h y)
      _ = g (‖v‖ • (y : ClockEuclidean)) := (hg _ _).symm
      _ = g v := congrArg g hrecover

theorem sphereProfile_eq_iff_euclidean
    (R S : ClockEuclidean ≃ₗᵢ[ℝ] ClockEuclidean) :
    sphereRotationProfile R = sphereRotationProfile S ↔
      euclideanFieldProfile R = euclideanFieldProfile S := by
  constructor
  · intro h
    apply homogeneous_eight_eq_of_sphere_eq _ _
      (euclideanFieldProfile_smul R) (euclideanFieldProfile_smul S)
    intro y
    exact congrFun h y
  · intro h
    funext y
    exact congrFun h (y : ClockEuclidean)

/-- Exact pointwise sphere-profile criterion for the actual counted collisions. -/
theorem clockCollision_iff_sphereProfiles {n : ℕ} (hn : 1 ≤ n) {k l : VecZ}
    (hk : k ∈ shell n) (hl : l ∈ shell n) :
    clockCollision k l ↔
      sphereRotationProfile (clockRotation (castZ k) (castZ_norm_pos hn hk)) =
      sphereRotationProfile (clockRotation (castZ l) (castZ_norm_pos hn hl)) := by
  rw [clockCollision_iff_rotated hn hk hl, sphereProfile_eq_iff_euclidean]
  constructor
  · intro h
    funext v
    unfold euclideanFieldProfile
    rw [unweigh_clockRotation, unweigh_clockRotation]
    exact congrFun h (unweigh v)
  · intro h
    funext v
    have he := congrFun h (weigh v)
    change fieldNormPoly (unweigh (clockRotation (castZ k) (castZ_norm_pos hn hk) (weigh v))) =
      fieldNormPoly (unweigh (clockRotation (castZ l) (castZ_norm_pos hn hl) (weigh v))) at he
    rw [unweigh_clockRotation, unweigh_clockRotation, unweigh_weigh] at he
    exact he

theorem clockCollision_iff_physicalSphereProfiles {n : ℕ} (hn : 1 ≤ n) {k l : VecZ}
    (hk : k ∈ shell n) (hl : l ∈ shell n) :
    clockCollision k l ↔
      sphereRotationProfile (clockRotation (physicalVec k) (physicalVec_norm_pos hn hk)) =
      sphereRotationProfile (clockRotation (physicalVec l) (physicalVec_norm_pos hn hl)) := by
  rw [physicalVec_clockRotation hn hk, physicalVec_clockRotation hn hl]
  exact clockCollision_iff_sphereProfiles hn hk hl

instance sphereRawMeasure_isOpenPosMeasure : Measure.IsOpenPosMeasure sphereRawMeasure := by
  unfold sphereRawMeasure
  infer_instance

instance sphereMeasure_isOpenPosMeasure : Measure.IsOpenPosMeasure sphereMeasure := by
  unfold sphereMeasure
  apply Measure.isOpenPosMeasure_smul sphereRawMeasure
  exact ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)

theorem sphereRotationProfile_continuous
    (R : ClockEuclidean ≃ₗᵢ[ℝ] ClockEuclidean) : Continuous (sphereRotationProfile R) :=
  sphereFieldNorm_continuous.comp (sphereRotation R).continuous

/-- Continuous actual profiles cannot differ only on a sphere-null set. -/
theorem sphereProfiles_ae_eq_iff_eq
    (R S : ClockEuclidean ≃ₗᵢ[ℝ] ClockEuclidean) :
    sphereRotationProfile R =ᵐ[sphereMeasure] sphereRotationProfile S ↔
      sphereRotationProfile R = sphereRotationProfile S :=
  (sphereRotationProfile_continuous R).ae_eq_iff_eq sphereMeasure
    (sphereRotationProfile_continuous S)

/-- The normalization's collision relation is exactly equality a.e. of actual sphere profiles. -/
theorem clockCollision_iff_ae_sphereProfiles {n : ℕ} (hn : 1 ≤ n) {k l : VecZ}
    (hk : k ∈ shell n) (hl : l ∈ shell n) :
    clockCollision k l ↔
      sphereRotationProfile (clockRotation (castZ k) (castZ_norm_pos hn hk)) =ᵐ[sphereMeasure]
      sphereRotationProfile (clockRotation (castZ l) (castZ_norm_pos hn hl)) := by
  rw [sphereProfiles_ae_eq_iff_eq]
  exact clockCollision_iff_sphereProfiles hn hk hl

#print axioms clockCollision_iff_sphereProfiles
#print axioms clockCollision_iff_physicalSphereProfiles
#print axioms sphereProfiles_ae_eq_iff_eq
#print axioms clockCollision_iff_ae_sphereProfiles

end DesertOctavian
