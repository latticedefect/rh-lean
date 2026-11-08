import SphereMeasure

/-!
The original coordinate field-norm polynomial is positive almost everywhere
on the actual probability sphere. Its zeros lie in four proper linear
hyperplanes; nullity is proved from Haar measure and the conical definition
of sphere measure, not assumed as a phase-clock hypothesis.
-/
namespace DesertOctavian
open MeasureTheory
open scoped ENNReal NNReal Pointwise

noncomputable def embeddingRealLinear (a b : ℝ) : VecR →ₗ[ℝ] ℝ where
  toFun u := u 0+a*u 1+b*u 2+(a*b)*u 3
  map_add' u v := by simp only [Pi.add_apply]; ring
  map_smul' c u := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

noncomputable def sphereEmbeddingLinear (a b : ℝ) : ClockEuclidean →ₗ[ℝ] ℝ :=
  (embeddingRealLinear a b).comp coordinateEquiv.symm.toLinearMap

theorem sphereEmbeddingLinear_apply (a b : ℝ) (v : ClockEuclidean) :
    sphereEmbeddingLinear a b v =
      (unweigh v) 0+a*(unweigh v) 1+b*(unweigh v) 2+(a*b)*(unweigh v) 3 := rfl

theorem sphereEmbeddingLinear_ne_zero (a b : ℝ) : sphereEmbeddingLinear a b ≠ 0 := by
  intro h
  have he := congrArg (fun L : ClockEuclidean →ₗ[ℝ] ℝ => L (weigh ![1,0,0,0,0,0,0,0])) h
  change sphereEmbeddingLinear a b (weigh ![1,0,0,0,0,0,0,0]) = 0 at he
  rw [sphereEmbeddingLinear_apply, unweigh_weigh] at he
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at he
  norm_num at he

theorem sphere_linear_zero_measure (L : ClockEuclidean →ₗ[ℝ] ℝ) (hL : L ≠ 0) :
    sphereMeasure {y : ClockSphere | L (y : ClockEuclidean) = 0} = 0 := by
  have hker : LinearMap.ker L ≠ ⊤ := by
    intro h
    exact hL (LinearMap.ker_eq_top.mp h)
  have hv : (volume : Measure ClockEuclidean) (LinearMap.ker L : Set ClockEuclidean) = 0 :=
    Measure.addHaar_submodule volume (LinearMap.ker L) hker
  have hs : MeasurableSet {y : ClockSphere | L (y : ClockEuclidean) = 0} :=
    (isClosed_eq (L.continuous_of_finiteDimensional.comp continuous_subtype_val)
      continuous_const).measurableSet
  have hcone :
      Set.Ioo (0:ℝ) 1 • (Subtype.val '' {y : ClockSphere | L (y : ClockEuclidean) = 0}) ⊆
        (LinearMap.ker L : Set ClockEuclidean) := by
    rintro v ⟨a, ha, z, ⟨y, hy, rfl⟩, rfl⟩
    change L (a • (y : ClockEuclidean)) = 0
    rw [L.map_smul, hy, smul_zero]
  have hraw : sphereRawMeasure {y : ClockSphere | L (y : ClockEuclidean) = 0} = 0 := by
    unfold sphereRawMeasure
    rw [Measure.toSphere_apply' _ hs, measure_mono_null hcone hv, mul_zero]
  rw [sphereMeasure, Measure.smul_apply, hraw, smul_zero]

theorem sphere_embedding_real_ae_ne_zero (a b : ℝ) :
    ∀ᵐ (y : ClockSphere) ∂sphereMeasure, sphereEmbeddingLinear a b (y : ClockEuclidean) ≠ 0 := by
  rw [ae_iff]
  simpa only [not_ne_iff] using
    sphere_linear_zero_measure (sphereEmbeddingLinear a b) (sphereEmbeddingLinear_ne_zero a b)

theorem sphereFieldNorm_ae_ne_zero : ∀ᵐ y ∂sphereMeasure, sphereFieldNorm y ≠ 0 := by
  filter_upwards [sphere_embedding_real_ae_ne_zero (Real.sqrt 2) (Real.sqrt 3),
    sphere_embedding_real_ae_ne_zero (Real.sqrt 2) (-Real.sqrt 3),
    sphere_embedding_real_ae_ne_zero (-Real.sqrt 2) (Real.sqrt 3),
    sphere_embedding_real_ae_ne_zero (-Real.sqrt 2) (-Real.sqrt 3)] with y hpp hpm hmp hmm
  intro hz
  have h := (fieldNormPoly_eq_zero_iff (unweigh y)).mp hz
  rcases h with h | h | h | h
  · exact hpp ((embeddingModulus_eq_zero_iff _ _ _).mp h).1
  · exact hpm ((embeddingModulus_eq_zero_iff _ _ _).mp h).1
  · exact hmp ((embeddingModulus_eq_zero_iff _ _ _).mp h).1
  · exact hmm ((embeddingModulus_eq_zero_iff _ _ _).mp h).1

theorem sphereFieldNorm_ae_pos : ∀ᵐ y ∂sphereMeasure, 0 < sphereFieldNorm y := by
  filter_upwards [sphereFieldNorm_ae_ne_zero] with y hy
  exact lt_of_le_of_ne (fieldNormPoly_nonneg (unweigh y)) hy.symm

#print axioms sphere_linear_zero_measure
#print axioms sphereFieldNorm_ae_ne_zero
#print axioms sphereFieldNorm_ae_pos

end DesertOctavian
