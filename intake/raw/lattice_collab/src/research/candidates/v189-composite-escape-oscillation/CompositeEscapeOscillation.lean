import CompositePhaseEscape

/-! Ordered coordinate amplitudes carrying the actual composite oscillation.
The half factor, all ordered indices, unchanged V188 escape field and +I phase
are literal. At profile zeros smoothness comes from local vanishing, not phase
differentiability. Sphere endpoints restrict ambient functions and derivatives;
no frame sum, manifold derivative, integration by parts or decay is asserted. -/
noncomputable section
open scoped ContDiff Topology
open Filter
namespace DesertOctavian.V189

/-- Every ordered r,s, including r=s, with the literal rotation-frame half. -/
def compositeEscapeRotationCoefficient (b i j : VecR) (ε : ℝ) (r s : Fin 8)
    (v : ClockEuclidean) : ℝ :=
  (v r * V188.compositePhaseEscape b i j ε v s -
    v s * V188.compositePhaseEscape b i j ε v r) / 2

theorem compositeEscapeRotationCoefficient_contDiff (b i j : VecR) (ε : ℝ)
    (r s : Fin 8) : ContDiff ℝ ∞ (compositeEscapeRotationCoefficient b i j ε r s) := by
  exact (((EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) s).contDiff.comp
      (V188.compositePhaseEscape_contDiff b i j ε))).sub
    ((EuclideanSpace.proj (𝕜 := ℝ) s).contDiff.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.comp
        (V188.compositePhaseEscape_contDiff b i j ε)))).div_const 2

theorem compositeEscapeRotationCoefficient_eventually_zero (b i j : VecR)
    (ε : ℝ) (hε : 0 < ε) (r s : Fin 8) (v : ClockEuclidean)
    (hv : V181.compositeCrossGradientVector b i j v = 0) :
    compositeEscapeRotationCoefficient b i j ε r s =ᶠ[𝓝 v] 0 := by
  filter_upwards [V188.compositePhaseEscape_eventually_zero b i j ε hε v hv] with w hw
  simp [compositeEscapeRotationCoefficient, hw]

theorem compositeEscapeRotationCoefficient_eventually_zero_of_profile_zero
    (b i j : VecR) (ε : ℝ) (hε : 0 < ε) (r s : Fin 8) (v : ClockEuclidean)
    (hv : euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v = 0 ∨
      euclideanPolynomial V180.orthonormalInputPolynomial v = 0) :
    compositeEscapeRotationCoefficient b i j ε r s =ᶠ[𝓝 v] 0 :=
  compositeEscapeRotationCoefficient_eventually_zero b i j ε hε r s v
    (V185.compositeCrossGradientVector_zero_of_profile_zero b i j v hv)

/-- Independent amplitude-times-phase definition, with no additional cutoff. -/
def compositeEscapeOscillation (b i j : VecR) (ε t : ℝ) (r s : Fin 8)
    (v : ClockEuclidean) : ℂ :=
  (compositeEscapeRotationCoefficient b i j ε r s v : ℂ) *
    Complex.exp (Complex.I * ((t * V179.physicalCompositePhase b i j (unweigh v) : ℝ) : ℂ))

theorem compositeEscapeOscillation_eventually_zero (b i j : VecR)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) (r s : Fin 8) (v : ClockEuclidean)
    (hv : V181.compositeCrossGradientVector b i j v = 0) :
    compositeEscapeOscillation b i j ε t r s =ᶠ[𝓝 v] 0 := by
  filter_upwards [compositeEscapeRotationCoefficient_eventually_zero
    b i j ε hε r s v hv] with w hw
  simp [compositeEscapeOscillation, hw]

theorem compositeEscapeOscillation_eventually_zero_of_profile_zero
    (b i j : VecR) (ε : ℝ) (hε : 0 < ε) (t : ℝ) (r s : Fin 8) (v : ClockEuclidean)
    (hv : euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v = 0 ∨
      euclideanPolynomial V180.orthonormalInputPolynomial v = 0) :
    compositeEscapeOscillation b i j ε t r s =ᶠ[𝓝 v] 0 :=
  compositeEscapeOscillation_eventually_zero b i j ε hε t r s v
    (V185.compositeCrossGradientVector_zero_of_profile_zero b i j v hv)

/-- Global smoothness for arbitrary real composite parameters and every real t. -/
theorem compositeEscapeOscillation_contDiff (b i j : VecR)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) (r s : Fin 8) :
    ContDiff ℝ ∞ (compositeEscapeOscillation b i j ε t r s) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases hz : euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v = 0 ∨
      euclideanPolynomial V180.orthonormalInputPolynomial v = 0
  · exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      (compositeEscapeOscillation_eventually_zero_of_profile_zero b i j ε hε t r s v hz)
  · push_neg at hz
    have hp := V187.physicalCompositePhase_contDiffAt b i j v hz.2 hz.1
    have ht : ContDiffAt ℝ ∞ (fun w : ClockEuclidean =>
        ((t * V179.physicalCompositePhase b i j (unweigh w) : ℝ) : ℂ)) v :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp v (contDiffAt_const.mul hp)
    have he : ContDiffAt ℝ ∞ (fun w : ClockEuclidean =>
        Complex.exp (Complex.I *
          ((t * V179.physicalCompositePhase b i j (unweigh w) : ℝ) : ℂ))) v :=
      (contDiffAt_const.mul ht).cexp
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp v
      (compositeEscapeRotationCoefficient_contDiff b i j ε r s).contDiffAt).mul he

/-- Full ambient derivative; no nonzero-C premise excludes stationary points. -/
theorem compositeEscapeOscillation_fderiv (b i j : VecR) (ε t : ℝ) (r s : Fin 8)
    (v w : ClockEuclidean)
    (hQ : euclideanPolynomial V180.orthonormalInputPolynomial v ≠ 0)
    (hP : euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v ≠ 0) :
    fderiv ℝ (compositeEscapeOscillation b i j ε t r s) v w =
      Complex.exp (Complex.I * ((t * V179.physicalCompositePhase b i j (unweigh v) : ℝ) : ℂ)) *
        ((fderiv ℝ (compositeEscapeRotationCoefficient b i j ε r s) v w : ℝ) +
          Complex.I * (t : ℂ) * (compositeEscapeRotationCoefficient b i j ε r s v : ℂ) *
            (((8 * euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v *
              euclideanPolynomial V180.orthonormalInputPolynomial v)⁻¹ •
                innerSL ℝ (V181.compositeCrossGradientVector b i j v)) w : ℂ)) := by
  have ha := (compositeEscapeRotationCoefficient_contDiff b i j ε r s).differentiable
    (by norm_num) v |>.hasFDerivAt
  have hac := Complex.ofRealCLM.hasFDerivAt.comp v ha
  have hp := V181.physicalCompositePhase_hasFDerivAt_inner b i j v hQ hP
  have ht := Complex.ofRealCLM.hasFDerivAt.comp v (hp.const_smul t)
  have he := (ht.const_smul Complex.I).cexp
  have hmul := hac.mul he
  rw [show fderiv ℝ (compositeEscapeOscillation b i j ε t r s) v = _ from hmul.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Function.comp_apply,
    Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem compositeEscapeRotationCoefficient_fderiv_zero (b i j : VecR)
    (ε : ℝ) (hε : 0 < ε) (r s : Fin 8) (v : ClockEuclidean)
    (hv : V181.compositeCrossGradientVector b i j v = 0) :
    fderiv ℝ (compositeEscapeRotationCoefficient b i j ε r s) v = 0 := by
  have he := compositeEscapeRotationCoefficient_eventually_zero b i j ε hε r s v hv
  simpa only [fderiv_zero] using he.fderiv_eq (𝕜 := ℝ)

theorem compositeEscapeOscillation_fderiv_zero (b i j : VecR)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) (r s : Fin 8) (v : ClockEuclidean)
    (hv : V181.compositeCrossGradientVector b i j v = 0) :
    fderiv ℝ (compositeEscapeOscillation b i j ε t r s) v = 0 := by
  have he := compositeEscapeOscillation_eventually_zero b i j ε hε t r s v hv
  simpa only [fderiv_zero] using he.fderiv_eq (𝕜 := ℝ)

theorem compositeEscapeRotationCoefficient_fderiv_zero_of_profile_zero
    (b i j : VecR) (ε : ℝ) (hε : 0 < ε) (r s : Fin 8) (v : ClockEuclidean)
    (hv : euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v = 0 ∨
      euclideanPolynomial V180.orthonormalInputPolynomial v = 0) :
    fderiv ℝ (compositeEscapeRotationCoefficient b i j ε r s) v = 0 :=
  compositeEscapeRotationCoefficient_fderiv_zero b i j ε hε r s v
    (V185.compositeCrossGradientVector_zero_of_profile_zero b i j v hv)

theorem compositeEscapeOscillation_fderiv_zero_of_profile_zero
    (b i j : VecR) (ε : ℝ) (hε : 0 < ε) (t : ℝ) (r s : Fin 8) (v : ClockEuclidean)
    (hv : euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v = 0 ∨
      euclideanPolynomial V180.orthonormalInputPolynomial v = 0) :
    fderiv ℝ (compositeEscapeOscillation b i j ε t r s) v = 0 :=
  compositeEscapeOscillation_fderiv_zero b i j ε hε t r s v
    (V185.compositeCrossGradientVector_zero_of_profile_zero b i j v hv)

/-- Exact positive-shell restriction with original profiles and the literal half.
physicalVec retains k/12; return-after-outer retains both b and inverse norms. -/
theorem compositeEscapeRotationCoefficient_restrict_sphere (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n) (ε : ℝ)
    (r s : Fin 8) (y : ClockSphere) :
    compositeEscapeRotationCoefficient (physicalVec b.1) (physicalVec i.1)
      (physicalVec j.1) ε r s y.val =
      (8 * sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) *
        sphereFieldNorm y / ε^2 * phaseScalarQuotient
          (V187.compositeGradientRatio (physicalVec b.1) (physicalVec i.1)
            (physicalVec j.1) ε y.val)) *
              (y.val r * V181.compositeCrossGradientVector (physicalVec b.1)
                (physicalVec i.1) (physicalVec j.1) y.val s -
              y.val s * V181.compositeCrossGradientVector (physicalVec b.1)
                (physicalVec i.1) (physicalVec j.1) y.val r) / 2 := by
  rw [compositeEscapeRotationCoefficient,
    V188.compositePhaseEscape_restrict_sphere n hn m hm b i j ε y]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-- The original composite sphere phase, with no second cutoff in the amplitude. -/
theorem compositeEscapeOscillation_restrict_sphere (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n) (ε t : ℝ)
    (r s : Fin 8) (y : ClockSphere) :
    compositeEscapeOscillation (physicalVec b.1) (physicalVec i.1)
      (physicalVec j.1) ε t r s y.val =
      (((8 * sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) *
        sphereFieldNorm y / ε^2 * phaseScalarQuotient
          (V187.compositeGradientRatio (physicalVec b.1) (physicalVec i.1)
            (physicalVec j.1) ε y.val)) *
              (y.val r * V181.compositeCrossGradientVector (physicalVec b.1)
                (physicalVec i.1) (physicalVec j.1) y.val s -
              y.val s * V181.compositeCrossGradientVector (physicalVec b.1)
                (physicalVec i.1) (physicalVec j.1) y.val r) / 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((t * V179.compositePhase n hn m hm b i j y : ℝ) : ℂ)) := by
  rw [compositeEscapeOscillation, compositeEscapeRotationCoefficient_restrict_sphere
    n hn m hm b i j ε r s y, ← V179.compositePhase_eq_physical n hn m hm b i j y]

/-- Exact original integrand identity, valid also at either profile zero. -/
theorem compositeEscapeOscillation_eq_outerIntegrand (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n) (ε t : ℝ)
    (r s : Fin 8) (y : ClockSphere) :
    compositeEscapeOscillation (physicalVec b.1) (physicalVec i.1)
      (physicalVec j.1) ε t r s y.val =
      (compositeEscapeRotationCoefficient (physicalVec b.1) (physicalVec i.1)
        (physicalVec j.1) ε r s y.val : ℂ) * V177.outerIntegrand n hn m hm b i j t y := by
  rw [compositeEscapeOscillation, V179.outerIntegrand_eq_phase,
    V179.compositePhase_eq_physical]

/-- Ambient directional product rule at y.val, with literal original P,Q. -/
theorem compositeEscapeOscillation_fderiv_sphere (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n) (ε t : ℝ)
    (r s : Fin 8) (y : ClockSphere) (w : ClockEuclidean)
    (hQ : sphereFieldNorm y ≠ 0)
    (hP : sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) ≠ 0) :
    fderiv ℝ (compositeEscapeOscillation (physicalVec b.1) (physicalVec i.1)
      (physicalVec j.1) ε t r s) y.val w =
      Complex.exp (Complex.I * ((t * V179.compositePhase n hn m hm b i j y : ℝ) : ℂ)) *
        ((fderiv ℝ (compositeEscapeRotationCoefficient (physicalVec b.1) (physicalVec i.1)
          (physicalVec j.1) ε r s) y.val w : ℝ) +
          Complex.I * (t : ℂ) * (compositeEscapeRotationCoefficient (physicalVec b.1)
            (physicalVec i.1) (physicalVec j.1) ε r s y.val : ℂ) *
            (((8 * sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) *
              sphereFieldNorm y)⁻¹ • innerSL ℝ (V181.compositeCrossGradientVector
                (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) y.val)) w : ℂ)) := by
  have h := compositeEscapeOscillation_fderiv (physicalVec b.1) (physicalVec i.1)
    (physicalVec j.1) ε t r s y.val w
  simp only [euclideanPolynomial,
    V180.orthonormalCompositePolynomial_eval_sphere n hn m hm b i j y,
    V180.orthonormalInputPolynomial_eval_sphere,
    ← V179.compositePhase_eq_physical n hn m hm b i j y] at h
  exact h hQ hP

theorem compositeEscapeRotationCoefficient_eventually_zero_sphere
    (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (b : ShellIndex m) (i j : ShellIndex n) (ε : ℝ) (hε : 0 < ε)
    (r s : Fin 8) (y : ClockSphere)
    (hy : sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) = 0 ∨
      sphereFieldNorm y = 0) :
    compositeEscapeRotationCoefficient (physicalVec b.1) (physicalVec i.1)
      (physicalVec j.1) ε r s =ᶠ[𝓝 y.val] 0 := by
  apply compositeEscapeRotationCoefficient_eventually_zero_of_profile_zero _ _ _ ε hε
  simpa only [euclideanPolynomial,
    V180.orthonormalCompositePolynomial_eval_sphere n hn m hm b i j y,
    V180.orthonormalInputPolynomial_eval_sphere] using hy

theorem compositeEscapeOscillation_eventually_zero_sphere
    (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (b : ShellIndex m) (i j : ShellIndex n) (ε : ℝ) (hε : 0 < ε) (t : ℝ)
    (r s : Fin 8) (y : ClockSphere)
    (hy : sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) = 0 ∨
      sphereFieldNorm y = 0) :
    compositeEscapeOscillation (physicalVec b.1) (physicalVec i.1)
      (physicalVec j.1) ε t r s =ᶠ[𝓝 y.val] 0 := by
  apply compositeEscapeOscillation_eventually_zero_of_profile_zero _ _ _ ε hε
  simpa only [euclideanPolynomial,
    V180.orthonormalCompositePolynomial_eval_sphere n hn m hm b i j y,
    V180.orthonormalInputPolynomial_eval_sphere] using hy

theorem compositeEscapeRotationCoefficient_fderiv_zero_sphere
    (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (b : ShellIndex m) (i j : ShellIndex n) (ε : ℝ) (hε : 0 < ε)
    (r s : Fin 8) (y : ClockSphere)
    (hy : sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) = 0 ∨
      sphereFieldNorm y = 0) :
    fderiv ℝ (compositeEscapeRotationCoefficient (physicalVec b.1) (physicalVec i.1)
      (physicalVec j.1) ε r s) y.val = 0 := by
  have he := compositeEscapeRotationCoefficient_eventually_zero_sphere n hn m hm b i j ε hε r s y hy
  simpa only [fderiv_zero] using he.fderiv_eq (𝕜 := ℝ)

theorem compositeEscapeOscillation_fderiv_zero_sphere
    (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (b : ShellIndex m) (i j : ShellIndex n) (ε : ℝ) (hε : 0 < ε) (t : ℝ)
    (r s : Fin 8) (y : ClockSphere)
    (hy : sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) = 0 ∨
      sphereFieldNorm y = 0) :
    fderiv ℝ (compositeEscapeOscillation (physicalVec b.1) (physicalVec i.1)
      (physicalVec j.1) ε t r s) y.val = 0 := by
  have he := compositeEscapeOscillation_eventually_zero_sphere n hn m hm b i j ε hε t r s y hy
  simpa only [fderiv_zero] using he.fderiv_eq (𝕜 := ℝ)

end DesertOctavian.V189
