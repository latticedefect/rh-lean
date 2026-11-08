import CompositePolynomial
import PolynomialDifferential
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Uniform jets of the unchanged actual profiles. The physical normalized
collision is an isometry, so its varying-shell profiles transport the jets of
one fixed polynomial on the original Euclidean unit ball. -/
noncomputable section
open scoped ContDiff
namespace DesertOctavian.V194

/-- Exact coordinate transport of the literal normalized collision map. -/
def collisionEuclideanLinear (b i j : VecR) : ClockEuclidean →ₗ[ℝ] ClockEuclidean :=
  coordinateEquiv.toLinearMap.comp
    ((V151.collisionLinear b i j).comp coordinateEquiv.symm.toLinearMap)

theorem collisionEuclideanLinear_apply (b i j : VecR) (v : ClockEuclidean) :
    collisionEuclideanLinear b i j v = weigh (V151.collisionLinear b i j (unweigh v)) := rfl

theorem collisionEuclideanLinear_norm (b i j : VecR) (hb : b ≠ 0)
    (hi : 0 < normSq i) (hij : normSq i = normSq j) (v : ClockEuclidean) :
    ‖collisionEuclideanLinear b i j v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [collisionEuclideanLinear_apply, weigh_normSq,
    V151.collisionLinear_isometry b i j hb hi hij, normSq_unweigh]

/-- An isometry of the actual ambient norm, without replacing either factor. -/
def collisionEuclideanIsometry (b i j : VecR) (hb : b ≠ 0)
    (hi : 0 < normSq i) (hij : normSq i = normSq j) :
    ClockEuclidean →ₗᵢ[ℝ] ClockEuclidean where
  toLinearMap := collisionEuclideanLinear b i j
  norm_map' := collisionEuclideanLinear_norm b i j hb hi hij

/-- Exact profile identification on the entire ambient space. -/
theorem compositePolynomial_eq_input_comp (b i j : VecR) (hb : b ≠ 0)
    (hi : 0 < normSq i) (hij : normSq i = normSq j) :
    euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) =
      euclideanPolynomial V180.orthonormalInputPolynomial ∘
        collisionEuclideanIsometry b i j hb hi hij := by
  funext v
  change MvPolynomial.eval _ _ = MvPolynomial.eval _ _
  rw [V180.orthonormalCompositePolynomial_eval, V180.orthonormalInputPolynomial_eval]
  change fieldNormPoly (V151.collisionLinear b i j (unweigh v)) =
    fieldNormPoly (unweigh (weigh (V151.collisionLinear b i j (unweigh v))))
  rw [unweigh_weigh]

/-- First ambient derivative transport through a fixed ambient isometry. -/
theorem fderiv_comp_isometry (f : ClockEuclidean → ℝ) (hf : ContDiff ℝ ∞ f)
    (U : ClockEuclidean →ₗᵢ[ℝ] ClockEuclidean) (v : ClockEuclidean) :
    fderiv ℝ (f ∘ U) v = (fderiv ℝ f (U v)).comp U.toContinuousLinearMap := by
  exact ((hf.differentiable (by simp) (U v)).hasFDerivAt.comp v
    U.toContinuousLinearMap.hasFDerivAt).fderiv

/-- The full iterated derivative, with the isometry in both argument slots. -/
theorem second_fderiv_comp_isometry_apply (f : ClockEuclidean → ℝ)
    (hf : ContDiff ℝ ∞ f) (U : ClockEuclidean →ₗᵢ[ℝ] ClockEuclidean)
    (v a b : ClockEuclidean) :
    fderiv ℝ (fun w => fderiv ℝ (f ∘ U) w) v a b =
      fderiv ℝ (fun w => fderiv ℝ f w) (U v) (U a) (U b) := by
  let T : (ClockEuclidean →L[ℝ] ℝ) →L[ℝ] (ClockEuclidean →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ ClockEuclidean ClockEuclidean ℝ).flip U.toContinuousLinearMap
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have he : (fun w => fderiv ℝ (f ∘ U) w) =
      fun w => T (fderiv ℝ f (U w)) := by
    funext w
    exact fderiv_comp_isometry f hf U w
  rw [he]
  have hd := T.hasFDerivAt.comp v
    (((hdf.differentiable (by simp) (U v)).hasFDerivAt).comp v
      U.toContinuousLinearMap.hasFDerivAt)
  change (fderiv ℝ (T ∘ fderiv ℝ f ∘ U) v) a b = _
  rw [hd.fderiv]
  rfl

theorem fderiv_comp_isometry_norm_le (f : ClockEuclidean → ℝ)
    (hf : ContDiff ℝ ∞ f) (U : ClockEuclidean →ₗᵢ[ℝ] ClockEuclidean)
    (v : ClockEuclidean) :
    ‖fderiv ℝ (f ∘ U) v‖ ≤ ‖fderiv ℝ f (U v)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro a
  rw [fderiv_comp_isometry f hf U]
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    U.norm_map] using (fderiv ℝ f (U v)).le_opNorm (U a)

theorem second_fderiv_comp_isometry_norm_le (f : ClockEuclidean → ℝ)
    (hf : ContDiff ℝ ∞ f) (U : ClockEuclidean →ₗᵢ[ℝ] ClockEuclidean)
    (v : ClockEuclidean) :
    ‖fderiv ℝ (fun w => fderiv ℝ (f ∘ U) w) v‖ ≤
      ‖fderiv ℝ (fun w => fderiv ℝ f w) (U v)‖ := by
  refine (fderiv ℝ (fun w => fderiv ℝ (f ∘ U) w) v).opNorm_le_bound
    (norm_nonneg (fderiv ℝ (fun w => fderiv ℝ f w) (U v))) ?_
  intro a
  refine (fderiv ℝ (fun w => fderiv ℝ (f ∘ U) w) v a).opNorm_le_bound
    (mul_nonneg (norm_nonneg (fderiv ℝ (fun w => fderiv ℝ f w) (U v)))
      (norm_nonneg a)) ?_
  intro b
  rw [second_fderiv_comp_isometry_apply f hf U]
  calc
    _ ≤ ‖fderiv ℝ (fun w => fderiv ℝ f w) (U v) (U a)‖ * ‖U b‖ :=
      (fderiv ℝ (fun w => fderiv ℝ f w) (U v) (U a)).le_opNorm (U b)
    _ ≤ (‖fderiv ℝ (fun w => fderiv ℝ f w) (U v)‖ * ‖U a‖) * ‖U b‖ := by
      gcongr
      exact (fderiv ℝ (fun w => fderiv ℝ f w) (U v)).le_opNorm (U a)
    _ = _ := by rw [U.norm_map, U.norm_map]

/-- Compactness is used only for the one fixed input polynomial. -/
theorem inputPolynomial_uniform_jets :
    ∃ L : ℝ, 0 < L ∧ ∀ v : ClockEuclidean, ‖v‖ ≤ 1 →
      ‖euclideanPolynomial V180.orthonormalInputPolynomial v‖ ≤ L ∧
      ‖fderiv ℝ (euclideanPolynomial V180.orthonormalInputPolynomial) v‖ ≤ L ∧
      ‖fderiv ℝ (fun w => fderiv ℝ
        (euclideanPolynomial V180.orthonormalInputPolynomial) w) v‖ ≤ L := by
  let f := euclideanPolynomial V180.orthonormalInputPolynomial
  have hf : ContDiff ℝ ∞ f := euclideanPolynomial_contDiff _
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hc := isCompact_closedBall (0 : ClockEuclidean) (1 : ℝ)
  obtain ⟨C₀, h₀⟩ := hc.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨C₁, h₁⟩ := hc.exists_bound_of_continuousOn hdf.continuous.continuousOn
  obtain ⟨C₂, h₂⟩ := hc.exists_bound_of_continuousOn
    (hdf.continuous_fderiv (by simp)).continuousOn
  refine ⟨1 + |C₀| + |C₁| + |C₂|, by positivity, fun v hv => ?_⟩
  have hv' : v ∈ Metric.closedBall (0 : ClockEuclidean) 1 := by simpa using hv
  have h0 := (h₀ v hv').trans (le_abs_self C₀)
  have h1 := (h₁ v hv').trans (le_abs_self C₁)
  have h2 := (h₂ v hv').trans (le_abs_self C₂)
  have ha := abs_nonneg C₀
  have hb := abs_nonneg C₁
  have hc' := abs_nonneg C₂
  exact ⟨by linarith, by linarith, by linarith⟩

/-- One bound precedes every positive physical shell and ordered triple.
The stronger closed-ball conclusion includes profile matches and zeros. -/
theorem actual_profile_uniform_jets_closedBall :
    ∃ L : ℝ, 0 < L ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (m : ℕ), 1 ≤ m →
      ∀ (b : ShellIndex m) (i j : ShellIndex n) (v : ClockEuclidean), ‖v‖ ≤ 1 →
      ‖euclideanPolynomial (V180.orthonormalCompositePolynomial
        (physicalVec b.1) (physicalVec i.1) (physicalVec j.1)) v‖ ≤ L ∧
      ‖euclideanPolynomial V180.orthonormalInputPolynomial v‖ ≤ L ∧
      ‖fderiv ℝ (euclideanPolynomial (V180.orthonormalCompositePolynomial
        (physicalVec b.1) (physicalVec i.1) (physicalVec j.1))) v‖ ≤ L ∧
      ‖fderiv ℝ (euclideanPolynomial V180.orthonormalInputPolynomial) v‖ ≤ L ∧
      ‖fderiv ℝ (fun w => fderiv ℝ (euclideanPolynomial
        (V180.orthonormalCompositePolynomial
          (physicalVec b.1) (physicalVec i.1) (physicalVec j.1))) w) v‖ ≤ L ∧
      ‖fderiv ℝ (fun w => fderiv ℝ
        (euclideanPolynomial V180.orthonormalInputPolynomial) w) v‖ ≤ L := by
  obtain ⟨L, hL, h⟩ := inputPolynomial_uniform_jets
  refine ⟨L, hL, fun n hn m hm b i j v hv => ?_⟩
  have hb : physicalVec b.1 ≠ 0 :=
    (normSq_eq_zero_iff _).not.mp (ne_of_gt (physicalVec_norm_pos hm b.2))
  have hi := physicalVec_norm_pos hn i.2
  have hij : normSq (physicalVec i.1) = normSq (physicalVec j.1) := by
    rw [physicalVec_norm_shell i.2, physicalVec_norm_shell j.2]
  let U := collisionEuclideanIsometry (physicalVec b.1) (physicalVec i.1)
    (physicalVec j.1) hb hi hij
  have he := compositePolynomial_eq_input_comp (physicalVec b.1) (physicalVec i.1)
    (physicalVec j.1) hb hi hij
  have hvU : ‖U v‖ ≤ 1 := by rw [U.norm_map]; exact hv
  obtain ⟨hv0, hv1, hv2⟩ := h v hv
  obtain ⟨hU0, hU1, hU2⟩ := h (U v) hvU
  rw [he]
  exact ⟨hU0, hv0,
    (fderiv_comp_isometry_norm_le _ (euclideanPolynomial_contDiff _) U v).trans hU1,
    hv1,
    (second_fderiv_comp_isometry_norm_le _ (euclideanPolynomial_contDiff _) U v).trans hU2,
    hv2⟩

/-- Exact original-sphere endpoint with ambient first and second derivatives. -/
theorem actual_profile_uniform_jets_sphere :
    ∃ L : ℝ, 0 < L ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (m : ℕ), 1 ≤ m →
      ∀ (b : ShellIndex m) (i j : ShellIndex n) (v : ClockSphere),
      ‖euclideanPolynomial (V180.orthonormalCompositePolynomial
        (physicalVec b.1) (physicalVec i.1) (physicalVec j.1)) v‖ ≤ L ∧
      ‖euclideanPolynomial V180.orthonormalInputPolynomial v‖ ≤ L ∧
      ‖fderiv ℝ (euclideanPolynomial (V180.orthonormalCompositePolynomial
        (physicalVec b.1) (physicalVec i.1) (physicalVec j.1))) v‖ ≤ L ∧
      ‖fderiv ℝ (euclideanPolynomial V180.orthonormalInputPolynomial) v‖ ≤ L ∧
      ‖fderiv ℝ (fun w => fderiv ℝ (euclideanPolynomial
        (V180.orthonormalCompositePolynomial
          (physicalVec b.1) (physicalVec i.1) (physicalVec j.1))) w) v‖ ≤ L ∧
      ‖fderiv ℝ (fun w => fderiv ℝ
        (euclideanPolynomial V180.orthonormalInputPolynomial) w) v‖ ≤ L := by
  obtain ⟨L, hL, h⟩ := actual_profile_uniform_jets_closedBall
  refine ⟨L, hL, fun n hn m hm b i j v => h n hn m hm b i j v ?_⟩
  exact le_of_eq (by simpa only [Metric.mem_sphere, dist_zero_right] using v.property)

end DesertOctavian.V194
