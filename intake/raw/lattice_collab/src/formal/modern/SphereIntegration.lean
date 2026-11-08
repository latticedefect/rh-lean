import SphereRotations
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace DesertOctavian
open MeasureTheory Filter Set
open scoped Topology

/-- Ambient directional derivative along a tangent coordinate rotation. -/
noncomputable def rotationDeriv (i j : Fin 8) (f : ClockEuclidean → ℂ)
    (x : ClockEuclidean) : ℂ := fderiv ℝ f x (coordinateGenerator i j x)

theorem continuous_rotationDeriv (i j : Fin 8) {f : ClockEuclidean → ℂ}
    (hf : ContDiff ℝ 1 f) : Continuous (rotationDeriv i j f) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply
    (contDiff_coordinateGenerator i j).continuous

theorem sphere_continuous_integrable {f : ClockSphere → ℂ} (hf : Continuous f) :
    Integrable f sphereMeasure :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The integral of a coordinate-rotation derivative vanishes for the existing
probability sphere. The proof differentiates its proved rotation invariance. -/
theorem integral_rotationDeriv_eq_zero {i j : Fin 8} (hij : i ≠ j)
    {f : ClockEuclidean → ℂ} (hf : ContDiff ℝ 1 f) :
    (∫ y : ClockSphere, rotationDeriv i j f y ∂sphereMeasure) = 0 := by
  let H : ℝ → ClockSphere → ℂ := fun t y => f (coordinateRotate i j t y)
  let D : ℝ → ClockSphere → ℂ := fun t y =>
    rotationDeriv i j f (coordinateRotate i j t y)
  have hinc : Continuous (fun p : ℝ × ClockSphere => (p.1, p.2.val)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hcR : Continuous (fun p : ℝ × ClockSphere => coordinateRotate i j p.1 p.2.val) :=
    (contDiff_coordinateRotate i j).continuous.comp
      (f := fun p : ℝ × ClockSphere => (p.1, p.2.val)) hinc
  have hcH : Continuous (Function.uncurry H) := hf.continuous.comp hcR
  have hcD : Continuous (Function.uncurry D) :=
    (continuous_rotationDeriv i j hf).comp hcR
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set ClockSphere))).exists_bound_of_continuousOn
    (hcD.continuousOn : ContinuousOn (Function.uncurry D) (Icc (-1:ℝ) 1 ×ˢ univ))
  have hd (t : ℝ) (y : ClockSphere) : HasDerivAt (fun s => H s y) (D t y) t :=
    (hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
      (coordinateRotate_hasDerivAt_generator hij y t)
  have hzero : HasDerivAt (fun t => ∫ y, H t y ∂sphereMeasure)
      (∫ y, D 0 y ∂sphereMeasure) 0 := by
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Icc (-1:ℝ) 1) (bound := fun _ => C)
      (Icc_mem_nhds (by norm_num) (by norm_num))
      (Eventually.of_forall fun t =>
        (hcH.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (sphere_continuous_integrable (hcH.comp (continuous_const.prodMk continuous_id)))
      (hcD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y t ht => hC (t,y) ⟨ht, mem_univ y⟩)
      (integrable_const C)
      (Eventually.of_forall fun y t _ => hd t y)).2
  have hinv (t : ℝ) : (∫ y, H t y ∂sphereMeasure) =
      ∫ y : ClockSphere, f y ∂sphereMeasure := by
    exact (sphereRotation_measurePreserving (coordinateRotation i j hij t)).integral_comp
      (sphereRotation (coordinateRotation i j hij t)).measurableEmbedding
      (fun y : ClockSphere => f y)
  have hconst : HasDerivAt (fun t => ∫ y, H t y ∂sphereMeasure) 0 0 := by
    simpa only [hinv] using hasDerivAt_const (0:ℝ) (∫ y : ClockSphere, f y ∂sphereMeasure)
  have hz := hzero.unique hconst
  simpa only [D, coordinateRotate_zero] using hz

theorem rotationDeriv_mul (i j : Fin 8) {f g : ClockEuclidean → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (x : ClockEuclidean) :
    rotationDeriv i j (fun z => f z * g z) x =
      rotationDeriv i j f x * g x + f x * rotationDeriv i j g x := by
  have hd := (hf.differentiable (by norm_num) x).hasFDerivAt.mul
    (hg.differentiable (by norm_num) x).hasFDerivAt
  change (fderiv ℝ (f * g) x) (coordinateGenerator i j x) = _
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, rotationDeriv]
  ring

/-- Exact integration by parts on the actual sphere, for ambient C1 functions. -/
theorem sphere_rotation_integration_by_parts {i j : Fin 8} (hij : i ≠ j)
    {f g : ClockEuclidean → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    (∫ y : ClockSphere, f y * rotationDeriv i j g y ∂sphereMeasure) =
      -(∫ y : ClockSphere, rotationDeriv i j f y * g y ∂sphereMeasure) := by
  have h := integral_rotationDeriv_eq_zero hij (hf.mul hg)
  simp_rw [rotationDeriv_mul i j hf hg] at h
  have h1 : Integrable (fun y : ClockSphere => rotationDeriv i j f y * g y) sphereMeasure :=
    sphere_continuous_integrable (((continuous_rotationDeriv i j hf).mul hg.continuous).comp continuous_subtype_val)
  have h2 : Integrable (fun y : ClockSphere => f y * rotationDeriv i j g y) sphereMeasure :=
    sphere_continuous_integrable ((hf.continuous.mul (continuous_rotationDeriv i j hg)).comp continuous_subtype_val)
  rw [integral_add h1 h2] at h
  exact eq_neg_of_add_eq_zero_right h

end DesertOctavian
