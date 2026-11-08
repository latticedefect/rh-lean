import CompositePhaseLocalization

/-! A smooth escape field for the actual composite phase. The unchanged profiles
P,Q, oriented vector C=P*dQ-Q*dP and V187 cutoff are used literally. The phase
directional identity assumes only nonzero evaluated profiles, so it includes
stationary points. Sphere statements are ambient restrictions, not manifold
derivatives. No oscillatory amplitude, integration by parts or decay is asserted. -/
noncomputable section
open scoped ContDiff Topology
open Filter
namespace DesertOctavian.V188

/-- Independent total real escape field for the unchanged composite cutoff. -/
def compositePhaseEscape (b i j : VecR) (ε : ℝ) (v : ClockEuclidean) : ClockEuclidean :=
  (8 * euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v *
    euclideanPolynomial V180.orthonormalInputPolynomial v / ε^2 *
      phaseScalarQuotient (V187.compositeGradientRatio b i j ε v)) •
        V181.compositeCrossGradientVector b i j v

theorem compositePhaseEscape_contDiff (b i j : VecR) (ε : ℝ) :
    ContDiff ℝ ∞ (compositePhaseEscape b i j ε) := by
  exact ((((contDiff_const.mul
    (euclideanPolynomial_contDiff (V180.orthonormalCompositePolynomial b i j))).mul
      (euclideanPolynomial_contDiff V180.orthonormalInputPolynomial)).div_const _).mul
        (phaseScalarQuotient_contDiff.comp (V187.compositeGradientRatio_contDiff b i j ε))).smul
          (V187.compositeCrossGradientVector_contDiff b i j)

theorem compositePhaseEscape_inner_radial (b i j : VecR) (ε : ℝ) (v : ClockEuclidean) :
    inner ℝ v (compositePhaseEscape b i j ε v) = 0 := by
  rw [compositePhaseEscape, inner_smul_right, V185.compositeCrossGradient_inner_radial,
    mul_zero]

theorem compositePhaseEscape_zero_of_cutoff_zero (b i j : VecR) (ε : ℝ)
    (v : ClockEuclidean) (hv : V187.compositePhaseCutoff b i j ε v = 0) :
    compositePhaseEscape b i j ε v = 0 := by
  simp only [V187.compositePhaseCutoff] at hv
  simp [compositePhaseEscape, phaseScalarQuotient, hv]

theorem compositePhaseEscape_eventually_zero (b i j : VecR) (ε : ℝ) (hε : 0 < ε)
    (v : ClockEuclidean) (hv : V181.compositeCrossGradientVector b i j v = 0) :
    compositePhaseEscape b i j ε =ᶠ[𝓝 v] 0 := by
  filter_upwards [V187.compositePhaseCutoff_eventually_zero b i j ε hε v hv] with w hw
  exact compositePhaseEscape_zero_of_cutoff_zero b i j ε w hw

theorem compositePhaseEscape_eventually_zero_of_profile_zero
    (b i j : VecR) (ε : ℝ) (hε : 0 < ε) (v : ClockEuclidean)
    (hv : euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v = 0 ∨
      euclideanPolynomial V180.orthonormalInputPolynomial v = 0) :
    compositePhaseEscape b i j ε =ᶠ[𝓝 v] 0 :=
  compositePhaseEscape_eventually_zero b i j ε hε v
    (V185.compositeCrossGradientVector_zero_of_profile_zero b i j v hv)

/-- No nonzero-C premise: the same identity covers regular stationary points. -/
theorem compositePhaseDifferential_escape (b i j : VecR) (ε : ℝ) (hε : 0 < ε)
    (v : ClockEuclidean)
    (hQ : euclideanPolynomial V180.orthonormalInputPolynomial v ≠ 0)
    (hP : euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v ≠ 0) :
    ((8 * euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v *
      euclideanPolynomial V180.orthonormalInputPolynomial v)⁻¹ •
        innerSL ℝ (V181.compositeCrossGradientVector b i j v))
          (compositePhaseEscape b i j ε v) = V187.compositePhaseCutoff b i j ε v := by
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply,
    compositePhaseEscape, inner_smul_right, real_inner_self_eq_norm_sq]
  calc
    _ = V187.compositeGradientRatio b i j ε v *
        phaseScalarQuotient (V187.compositeGradientRatio b i j ε v) := by
      unfold V187.compositeGradientRatio
      field_simp
    _ = _ := phaseScalarQuotient_mul _

/-- The derivative is of V179's actual physical phase pulled back by unweigh. -/
theorem physicalCompositePhase_fderiv_escape (b i j : VecR) (ε : ℝ) (hε : 0 < ε)
    (v : ClockEuclidean)
    (hQ : euclideanPolynomial V180.orthonormalInputPolynomial v ≠ 0)
    (hP : euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v ≠ 0) :
    (fderiv ℝ (fun w : ClockEuclidean => V179.physicalCompositePhase b i j (unweigh w)) v)
      (compositePhaseEscape b i j ε v) = V187.compositePhaseCutoff b i j ε v := by
  rw [(V181.physicalCompositePhase_hasFDerivAt_inner b i j v hQ hP).fderiv]
  exact compositePhaseDifferential_escape b i j ε hε v hQ hP

/-- Exact positive-shell restriction, displaying the original P and Q. -/
theorem compositePhaseEscape_restrict_sphere (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n) (ε : ℝ)
    (y : ClockSphere) :
    compositePhaseEscape (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) ε y.val =
      (8 * sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) *
        sphereFieldNorm y / ε^2 * phaseScalarQuotient
          (V187.compositeGradientRatio (physicalVec b.1) (physicalVec i.1)
            (physicalVec j.1) ε y.val)) •
              V181.compositeCrossGradientVector (physicalVec b.1)
                (physicalVec i.1) (physicalVec j.1) y.val := by
  simp only [compositePhaseEscape, euclideanPolynomial,
    V180.orthonormalCompositePolynomial_eval_sphere n hn m hm b i j y,
    V180.orthonormalInputPolynomial_eval_sphere]

theorem compositePhaseEscape_inner_radial_sphere (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n) (ε : ℝ)
    (y : ClockSphere) :
    inner ℝ y.val
      ((8 * sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) *
        sphereFieldNorm y / ε^2 * phaseScalarQuotient
          (V187.compositeGradientRatio (physicalVec b.1) (physicalVec i.1)
            (physicalVec j.1) ε y.val)) •
              V181.compositeCrossGradientVector (physicalVec b.1)
                (physicalVec i.1) (physicalVec j.1) y.val) = 0 := by
  rw [← compositePhaseEscape_restrict_sphere n hn m hm b i j ε y]
  exact compositePhaseEscape_inner_radial _ _ _ _ _

/-- The original sphere profiles are the only pointwise nonvanishing premises. -/
theorem compositePhaseDifferential_escape_sphere (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (ε : ℝ) (hε : 0 < ε) (y : ClockSphere)
    (hQ : sphereFieldNorm y ≠ 0)
    (hP : sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) ≠ 0) :
    ((8 * sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) *
      sphereFieldNorm y)⁻¹ • innerSL ℝ (V181.compositeCrossGradientVector
        (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) y.val))
          (compositePhaseEscape (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) ε y.val) =
            V187.compositePhaseCutoff (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) ε y.val := by
  have h := compositePhaseDifferential_escape
    (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) ε hε y.val
  simp only [euclideanPolynomial,
    V180.orthonormalCompositePolynomial_eval_sphere n hn m hm b i j y,
    V180.orthonormalInputPolynomial_eval_sphere] at h
  exact h hQ hP

/-- Ambient derivative at the actual sphere point. V181's unchanged function
restriction identifies this ambient phase with V179.compositePhase on the sphere. -/
theorem physicalCompositePhase_fderiv_escape_sphere (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (ε : ℝ) (hε : 0 < ε) (y : ClockSphere)
    (hQ : sphereFieldNorm y ≠ 0)
    (hP : sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) ≠ 0) :
    (fderiv ℝ (fun w : ClockEuclidean => V179.physicalCompositePhase
      (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) (unweigh w)) y.val)
        (compositePhaseEscape (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) ε y.val) =
          V187.compositePhaseCutoff (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) ε y.val := by
  apply physicalCompositePhase_fderiv_escape _ _ _ ε hε
  · simpa only [euclideanPolynomial, V180.orthonormalInputPolynomial_eval_sphere] using hQ
  · simpa only [euclideanPolynomial,
      V180.orthonormalCompositePolynomial_eval_sphere n hn m hm b i j y] using hP

end DesertOctavian.V188
