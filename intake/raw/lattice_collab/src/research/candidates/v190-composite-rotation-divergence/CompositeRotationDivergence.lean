import CompositeEscapeOscillation
import RotationFrame

/-! The full ordered rotation frame of the actual composite escape, its exact
phase contraction and its independent finite ambient divergence. All sphere
identities are pointwise, including profile zeros. No integration, cost, decay,
height estimate or manifold derivative is asserted. -/
noncomputable section
open scoped BigOperators ContDiff
namespace DesertOctavian.V190

/-- The literal half in V189 cancels the full ordered frame's factor two. -/
theorem compositeEscapeRotationCoefficient_frame (b i j : VecR) (ε : ℝ)
    (y : ClockSphere) :
    (∑ r : Fin 8, ∑ s : Fin 8,
      V189.compositeEscapeRotationCoefficient b i j ε r s y.val •
        coordinateTangent r s y.val) = V188.compositePhaseEscape b i j ε y.val := by
  calc
    _ = (1 / 2 : ℝ) • (∑ r : Fin 8, ∑ s : Fin 8,
        (y.val r * V188.compositePhaseEscape b i j ε y.val s -
          y.val s * V188.compositePhaseEscape b i j ε y.val r) •
            coordinateTangent r s y.val) := by
      simp only [Finset.smul_sum, smul_smul, V189.compositeEscapeRotationCoefficient,
        div_eq_mul_inv, one_mul, mul_comm (2 : ℝ)⁻¹]
    _ = _ := by
      rw [coordinateTangent_frame_sphere y _
        (V188.compositePhaseEscape_inner_radial b i j ε y.val), smul_smul]
      norm_num

/-- Explicit P,Q nonvanishing, with no exclusion of stationary C=0. -/
theorem compositeEscapeRotationCoefficient_phase (b i j : VecR)
    (ε : ℝ) (hε : 0 < ε) (y : ClockSphere)
    (hQ : euclideanPolynomial V180.orthonormalInputPolynomial y.val ≠ 0)
    (hP : euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) y.val ≠ 0) :
    (∑ r : Fin 8, ∑ s : Fin 8,
      V189.compositeEscapeRotationCoefficient b i j ε r s y.val *
        ((8 * euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) y.val *
          euclideanPolynomial V180.orthonormalInputPolynomial y.val)⁻¹ •
            innerSL ℝ (V181.compositeCrossGradientVector b i j y.val))
              (coordinateTangent r s y.val)) = V187.compositePhaseCutoff b i j ε y.val := by
  have h := congrArg
    ((8 * euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) y.val *
      euclideanPolynomial V180.orthonormalInputPolynomial y.val)⁻¹ •
        innerSL ℝ (V181.compositeCrossGradientVector b i j y.val))
          (compositeEscapeRotationCoefficient_frame b i j ε y)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  rw [h]
  exact V188.compositePhaseDifferential_escape b i j ε hε y.val hQ hP

/-- This derivative is of the actual physical phase composed with unweigh. -/
theorem compositeEscapeRotationCoefficient_fderiv_phase (b i j : VecR)
    (ε : ℝ) (hε : 0 < ε) (y : ClockSphere)
    (hQ : euclideanPolynomial V180.orthonormalInputPolynomial y.val ≠ 0)
    (hP : euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) y.val ≠ 0) :
    (∑ r : Fin 8, ∑ s : Fin 8,
      V189.compositeEscapeRotationCoefficient b i j ε r s y.val *
        (fderiv ℝ (fun w : ClockEuclidean => V179.physicalCompositePhase b i j (unweigh w))
          y.val) (coordinateTangent r s y.val)) = V187.compositePhaseCutoff b i j ε y.val := by
  rw [(V181.physicalCompositePhase_hasFDerivAt_inner b i j y.val hQ hP).fderiv]
  exact compositeEscapeRotationCoefficient_phase b i j ε hε y hQ hP

/-- Independent full ordered finite ambient rotation divergence. -/
def compositeEscapeDivergence (b i j : VecR) (ε : ℝ) (v : ClockEuclidean) : ℝ :=
  ∑ r : Fin 8, ∑ s : Fin 8,
    fderiv ℝ (V189.compositeEscapeRotationCoefficient b i j ε r s) v
      (coordinateTangent r s v)

theorem compositeEscapeDivergence_continuous (b i j : VecR) (ε : ℝ) :
    Continuous (compositeEscapeDivergence b i j ε) := by
  apply continuous_finset_sum
  intro r _
  apply continuous_finset_sum
  intro s _
  exact ((V189.compositeEscapeRotationCoefficient_contDiff b i j ε r s).continuous_fderiv
    (by norm_num)).clm_apply (contDiff_coordinateTangent r s).continuous

/-- All sphere points and every real t. At profile zeros the full derivatives
vanish locally; total-log phase differentiability is not used there. -/
theorem compositeEscape_divergence_identity (b i j : VecR)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) (y : ClockSphere) :
    (∑ r : Fin 8, ∑ s : Fin 8,
      tangentDeriv r s (V189.compositeEscapeOscillation b i j ε t r s) y.val) =
      Complex.exp (Complex.I * ((t * V179.physicalCompositePhase b i j (unweigh y.val) : ℝ) : ℂ)) *
        (compositeEscapeDivergence b i j ε y.val : ℂ) +
      Complex.I * (t : ℂ) * V187.localizedCompositeOscillation b i j ε t y.val := by
  by_cases hz : euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) y.val = 0 ∨
      euclideanPolynomial V180.orthonormalInputPolynomial y.val = 0
  · have hC := V185.compositeCrossGradientVector_zero_of_profile_zero b i j y.val hz
    have hχ := V187.compositePhaseCutoff_zero b i j ε hε y.val (by simpa [hC] using hε.le)
    simp only [tangentDeriv,
      V189.compositeEscapeOscillation_fderiv_zero_of_profile_zero b i j ε hε t _ _ y.val hz,
      ContinuousLinearMap.zero_apply, Finset.sum_const_zero, compositeEscapeDivergence,
      V189.compositeEscapeRotationCoefficient_fderiv_zero_of_profile_zero b i j ε hε _ _ y.val hz,
      Complex.ofReal_zero, mul_zero, V187.localizedCompositeOscillation, hχ, zero_mul, add_zero]
  · push_neg at hz
    simp only [tangentDeriv,
      V189.compositeEscapeOscillation_fderiv b i j ε t _ _ y.val _ hz.2 hz.1,
      mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hphase := compositeEscapeRotationCoefficient_phase b i j ε hε y hz.2 hz.1
    have hc : (∑ r : Fin 8, ∑ s : Fin 8,
        (V189.compositeEscapeRotationCoefficient b i j ε r s y.val : ℂ) *
          (((8 * euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) y.val *
            euclideanPolynomial V180.orthonormalInputPolynomial y.val)⁻¹ •
              innerSL ℝ (V181.compositeCrossGradientVector b i j y.val))
                (coordinateTangent r s y.val) : ℂ)) =
        (V187.compositePhaseCutoff b i j ε y.val : ℂ) := by exact_mod_cast hphase
    simp only [compositeEscapeDivergence, Complex.ofReal_sum, V187.localizedCompositeOscillation]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    simp only [mul_assoc] at hc
    rw [hc]
    ring

/-- Exact positive-shell frame restriction, retaining the original profiles.
physicalVec carries k/12; return-after-outer retains both b and inverse norms. -/
theorem compositeEscapeRotationCoefficient_frame_sphere (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n) (ε : ℝ)
    (y : ClockSphere) :
    (∑ r : Fin 8, ∑ s : Fin 8,
      V189.compositeEscapeRotationCoefficient (physicalVec b.1) (physicalVec i.1)
        (physicalVec j.1) ε r s y.val • coordinateTangent r s y.val) =
      (8 * sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) *
        sphereFieldNorm y / ε^2 * phaseScalarQuotient
          (V187.compositeGradientRatio (physicalVec b.1) (physicalVec i.1)
            (physicalVec j.1) ε y.val)) •
              V181.compositeCrossGradientVector (physicalVec b.1)
                (physicalVec i.1) (physicalVec j.1) y.val := by
  rw [compositeEscapeRotationCoefficient_frame,
    V188.compositePhaseEscape_restrict_sphere n hn m hm b i j ε y]

/-- The denominator displays the original composite and input sphere profiles. -/
theorem compositeEscapeRotationCoefficient_phase_sphere (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (ε : ℝ) (hε : 0 < ε) (y : ClockSphere)
    (hQ : sphereFieldNorm y ≠ 0)
    (hP : sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) ≠ 0) :
    (∑ r : Fin 8, ∑ s : Fin 8,
      V189.compositeEscapeRotationCoefficient (physicalVec b.1) (physicalVec i.1)
        (physicalVec j.1) ε r s y.val *
          ((8 * sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) *
            sphereFieldNorm y)⁻¹ • innerSL ℝ (V181.compositeCrossGradientVector
              (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) y.val))
                (coordinateTangent r s y.val)) =
      V187.compositePhaseCutoff (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) ε y.val := by
  have h := compositeEscapeRotationCoefficient_phase
    (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) ε hε y
  simp only [euclideanPolynomial,
    V180.orthonormalCompositePolynomial_eval_sphere n hn m hm b i j y,
    V180.orthonormalInputPolynomial_eval_sphere] at h
  exact h hQ hP

/-- Exact ambient derivative restriction with original nonzero profile premises. -/
theorem compositeEscapeRotationCoefficient_fderiv_phase_sphere (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (ε : ℝ) (hε : 0 < ε) (y : ClockSphere)
    (hQ : sphereFieldNorm y ≠ 0)
    (hP : sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) ≠ 0) :
    (∑ r : Fin 8, ∑ s : Fin 8,
      V189.compositeEscapeRotationCoefficient (physicalVec b.1) (physicalVec i.1)
        (physicalVec j.1) ε r s y.val *
          (fderiv ℝ (fun w : ClockEuclidean => V179.physicalCompositePhase
            (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) (unweigh w)) y.val)
              (coordinateTangent r s y.val)) =
      V187.compositePhaseCutoff (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) ε y.val := by
  apply compositeEscapeRotationCoefficient_fderiv_phase _ _ _ ε hε
  · simpa only [euclideanPolynomial, V180.orthonormalInputPolynomial_eval_sphere] using hQ
  · simpa only [euclideanPolynomial,
      V180.orthonormalCompositePolynomial_eval_sphere n hn m hm b i j y] using hP

/-- Every positive shell and sphere point, with V179's original sphere phase. -/
theorem compositeEscape_divergence_identity_sphere (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) (y : ClockSphere) :
    (∑ r : Fin 8, ∑ s : Fin 8,
      tangentDeriv r s (V189.compositeEscapeOscillation (physicalVec b.1) (physicalVec i.1)
        (physicalVec j.1) ε t r s) y.val) =
      Complex.exp (Complex.I * ((t * V179.compositePhase n hn m hm b i j y : ℝ) : ℂ)) *
        (compositeEscapeDivergence (physicalVec b.1) (physicalVec i.1)
          (physicalVec j.1) ε y.val : ℂ) +
      Complex.I * (t : ℂ) * V187.localizedCompositeOscillation (physicalVec b.1)
        (physicalVec i.1) (physicalVec j.1) ε t y.val := by
  rw [V179.compositePhase_eq_physical]
  exact compositeEscape_divergence_identity _ _ _ ε hε t y

/-- The same pointwise identity with the unchanged V177 actual integrand. -/
theorem compositeEscape_divergence_identity_outerIntegrand (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) (y : ClockSphere) :
    (∑ r : Fin 8, ∑ s : Fin 8,
      tangentDeriv r s (V189.compositeEscapeOscillation (physicalVec b.1) (physicalVec i.1)
        (physicalVec j.1) ε t r s) y.val) =
      V177.outerIntegrand n hn m hm b i j t y *
        (compositeEscapeDivergence (physicalVec b.1) (physicalVec i.1)
          (physicalVec j.1) ε y.val : ℂ) +
      Complex.I * (t : ℂ) * V187.localizedCompositeOscillation (physicalVec b.1)
        (physicalVec i.1) (physicalVec j.1) ε t y.val := by
  rw [V179.outerIntegrand_eq_phase]
  exact compositeEscape_divergence_identity_sphere n hn m hm b i j ε hε t y

end DesertOctavian.V190
