import PhaseCutoff
import SphereIntegration
import CompositeSphereSublevel
import CompositePhaseRegularity

/-! Smooth localization of the actual composite phase. The cutoff uses V181's
unchanged oriented cross-gradient. Profile zero strata are covered by local
vanishing, and the correlation is independently integrated on the original
probability sphere. No escape field or oscillatory decay is asserted. -/
noncomputable section
open scoped ContDiff Topology
open MeasureTheory Filter Set
namespace DesertOctavian.V187

theorem compositeCrossGradientVector_contDiff (b i j : VecR) :
    ContDiff ℝ ∞ (V181.compositeCrossGradientVector b i j) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 8 => ℝ)).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro r
  exact euclideanPolynomial_contDiff (V181.compositeCrossGradient b i j r)

def compositeGradientRatio (b i j : VecR) (ε : ℝ) (v : ClockEuclidean) : ℝ :=
  ‖V181.compositeCrossGradientVector b i j v‖^2 / ε^2

def compositePhaseCutoff (b i j : VecR) (ε : ℝ) (v : ClockEuclidean) : ℝ :=
  phaseScalarCutoff (compositeGradientRatio b i j ε v)

theorem compositeGradientRatio_contDiff (b i j : VecR) (ε : ℝ) :
    ContDiff ℝ ∞ (compositeGradientRatio b i j ε) :=
  ((contDiff_norm_sq ℝ).comp (compositeCrossGradientVector_contDiff b i j)).div_const _

theorem compositePhaseCutoff_contDiff (b i j : VecR) (ε : ℝ) :
    ContDiff ℝ ∞ (compositePhaseCutoff b i j ε) :=
  phaseScalarCutoff_contDiff.comp (compositeGradientRatio_contDiff b i j ε)

theorem compositePhaseCutoff_zero (b i j : VecR) (ε : ℝ) (hε : 0 < ε)
    (v : ClockEuclidean) (hv : ‖V181.compositeCrossGradientVector b i j v‖ ≤ ε) :
    compositePhaseCutoff b i j ε v = 0 := by
  apply phaseScalarCutoff_zero
  rw [abs_of_nonneg (by unfold compositeGradientRatio; positivity)]
  apply (div_le_one (sq_pos_of_pos hε)).mpr
  exact pow_le_pow_left₀ (norm_nonneg _) hv 2

theorem compositePhaseCutoff_one (b i j : VecR) (ε : ℝ) (hε : 0 < ε)
    (v : ClockEuclidean) (hv : 2*ε ≤ ‖V181.compositeCrossGradientVector b i j v‖) :
    compositePhaseCutoff b i j ε v = 1 := by
  apply phaseScalarCutoff_one
  rw [abs_of_nonneg (by unfold compositeGradientRatio; positivity)]
  apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 2*ε) hv 2
  nlinarith

theorem compositePhaseCutoff_mem_Icc (b i j : VecR) (ε : ℝ) (v : ClockEuclidean) :
    compositePhaseCutoff b i j ε v ∈ Icc (0:ℝ) 1 := phaseScalarCutoff_mem_Icc _

theorem compositePhaseCutoff_eventually_zero (b i j : VecR) (ε : ℝ) (hε : 0 < ε)
    (v : ClockEuclidean) (hv : V181.compositeCrossGradientVector b i j v = 0) :
    compositePhaseCutoff b i j ε =ᶠ[𝓝 v] 0 := by
  have hnorm : ‖V181.compositeCrossGradientVector b i j v‖ < ε := by simpa [hv] using hε
  have he : ∀ᶠ w in 𝓝 v, ‖V181.compositeCrossGradientVector b i j w‖ < ε :=
    (compositeCrossGradientVector_contDiff b i j).continuous.norm.continuousAt.eventually
      (gt_mem_nhds hnorm)
  filter_upwards [he] with w hw
  exact compositePhaseCutoff_zero b i j ε hε w hw.le

theorem physicalCompositePhase_contDiffAt (b i j : VecR) (v : ClockEuclidean)
    (hQ : euclideanPolynomial V180.orthonormalInputPolynomial v ≠ 0)
    (hP : euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : ClockEuclidean =>
      V179.physicalCompositePhase b i j (unweigh w)) v := by
  rw [funext (V181.physicalCompositePhase_eq_polynomial b i j)]
  exact (((euclideanPolynomial_contDiff V180.orthonormalInputPolynomial).contDiffAt.log hQ).sub
    ((euclideanPolynomial_contDiff (V180.orthonormalCompositePolynomial b i j)).contDiffAt.log hP)).const_smul
      (1 / 8 : ℝ)

/-- The positive exponential orientation and total-log phase are literal. -/
def localizedCompositeOscillation (b i j : VecR) (ε t : ℝ)
    (v : ClockEuclidean) : ℂ :=
  (compositePhaseCutoff b i j ε v : ℂ) *
    Complex.exp (Complex.I * ((t * V179.physicalCompositePhase b i j (unweigh v) : ℝ) : ℂ))

/-- Local cutoff vanishing supplies smoothness even when either profile is zero. -/
theorem localizedCompositeOscillation_contDiff (b i j : VecR)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    ContDiff ℝ ∞ (localizedCompositeOscillation b i j ε t) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases hz : euclideanPolynomial (V180.orthonormalCompositePolynomial b i j) v = 0 ∨
      euclideanPolynomial V180.orthonormalInputPolynomial v = 0
  · have hC := V185.compositeCrossGradientVector_zero_of_profile_zero b i j v hz
    have he := compositePhaseCutoff_eventually_zero b i j ε hε v hC
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [he] with w hw
    simp [localizedCompositeOscillation, hw]
  · push_neg at hz
    have hp := physicalCompositePhase_contDiffAt b i j v hz.2 hz.1
    have ht : ContDiffAt ℝ ∞ (fun w : ClockEuclidean =>
        ((t * V179.physicalCompositePhase b i j (unweigh w) : ℝ) : ℂ)) v :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp v (contDiffAt_const.mul hp)
    have he : ContDiffAt ℝ ∞ (fun w : ClockEuclidean =>
        Complex.exp (Complex.I *
          ((t * V179.physicalCompositePhase b i j (unweigh w) : ℝ) : ℂ))) v :=
      (contDiffAt_const.mul ht).cexp
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp v
      (compositePhaseCutoff_contDiff b i j ε).contDiffAt).mul he

/-- Exact all-shell sphere restriction, with physical k/12 and literal map order. -/
theorem localizedCompositeOscillation_restrict_sphere (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n) (ε t : ℝ)
    (y : ClockSphere) :
    localizedCompositeOscillation (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) ε t y.val =
      (compositePhaseCutoff (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) ε y.val : ℂ) *
        Complex.exp (Complex.I * ((t * V179.compositePhase n hn m hm b i j y : ℝ) : ℂ)) := by
  rw [localizedCompositeOscillation, ← V179.compositePhase_eq_physical n hn m hm b i j y]

/-- Independently defined integral of the exact localized actual phase. -/
def localizedCompositeCorrelation (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (b : ShellIndex m) (i j : ShellIndex n) (ε t : ℝ) : ℂ :=
  ∫ y : ClockSphere,
    (compositePhaseCutoff (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) ε y.val : ℂ) *
      Complex.exp (Complex.I * ((t * V179.compositePhase n hn m hm b i j y : ℝ) : ℂ)) ∂sphereMeasure

theorem localizedCompositeCorrelation_eq_ambient_integral (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n) (ε t : ℝ) :
    localizedCompositeCorrelation n hn m hm b i j ε t =
      ∫ y : ClockSphere, localizedCompositeOscillation
        (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) ε t y.val ∂sphereMeasure := by
  apply integral_congr_ae
  exact Eventually.of_forall (fun y =>
    (localizedCompositeOscillation_restrict_sphere n hn m hm b i j ε t y).symm)

theorem localizedCompositeCorrelation_integrable (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    Integrable (fun y : ClockSphere =>
      (compositePhaseCutoff (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) ε y.val : ℂ) *
        Complex.exp (Complex.I * ((t * V179.compositePhase n hn m hm b i j y : ℝ) : ℂ))) sphereMeasure := by
  have h := sphere_continuous_integrable
    ((localizedCompositeOscillation_contDiff (physicalVec b.1) (physicalVec i.1)
      (physicalVec j.1) ε hε t).continuous.comp continuous_subtype_val)
  exact h.congr (Eventually.of_forall
    (localizedCompositeOscillation_restrict_sphere n hn m hm b i j ε t))

/-- All triples satisfy this error bound, including profile-matching triples. -/
theorem outerCorrelation_localization_error (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    ‖V177.outerCorrelation n hn m hm b i j t - localizedCompositeCorrelation n hn m hm b i j ε t‖ ≤
      sphereMeasure.real {y : ClockSphere | ‖V181.compositeCrossGradientVector
        (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) y.val‖ ≤ 2*ε} := by
  let a : ClockSphere → ℂ := fun y =>
    Complex.exp (Complex.I * ((t * V179.compositePhase n hn m hm b i j y : ℝ) : ℂ))
  let c : ClockSphere → ℝ := fun y =>
    compositePhaseCutoff (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) ε y.val
  let f : ClockSphere → ℂ := fun y => (c y : ℂ) * a y
  let E := V184.compositeSphereGradientSublevel
    (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) (2*ε)
  have ha : Integrable a sphereMeasure := V179.phaseExp_integrable n hn m hm b i j t
  have hf : Integrable f sphereMeasure :=
    localizedCompositeCorrelation_integrable n hn m hm b i j ε hε t
  have hnorm (y : ClockSphere) : ‖a y - f y‖ ≤ 1 := by
    have hc := compositePhaseCutoff_mem_Icc (physicalVec b.1) (physicalVec i.1)
      (physicalVec j.1) ε y.val
    have he : ‖a y‖ = 1 := by simp [a, Complex.norm_exp]
    have hfact : a y - f y = ((1 - c y : ℝ) : ℂ) * a y := by
      simp only [f, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [hfact, norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs]
    apply abs_le.mpr
    change 0 ≤ c y ∧ c y ≤ 1 at hc
    constructor <;> linarith [hc.1, hc.2]
  have hzero (y : ClockSphere) (hy : y ∉ E) : a y - f y = 0 := by
    have hy' : 2*ε ≤ ‖V181.compositeCrossGradientVector
        (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) y.val‖ := (not_le.mp hy).le
    simp only [f, c, compositePhaseCutoff_one (physicalVec b.1) (physicalVec i.1)
      (physicalVec j.1) ε hε y.val hy', Complex.ofReal_one, one_mul, sub_self]
  have hind : E.indicator (fun y => a y - f y) = (fun y => a y - f y) := by
    funext y
    by_cases hy : y ∈ E
    · simp only [Set.indicator_of_mem hy]
    · simp only [Set.indicator_of_notMem hy, hzero y hy]
  rw [V179.outerCorrelation_eq_phase_integral, localizedCompositeCorrelation]
  change ‖(∫ y, a y ∂sphereMeasure) - ∫ y, f y ∂sphereMeasure‖ ≤ _
  rw [← integral_sub ha hf, ← hind,
    integral_indicator (V184.measurableSet_compositeSphereGradientSublevel
      (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) (2*ε))]
  simpa only [one_mul] using
    norm_setIntegral_le_of_norm_le_const (measure_lt_top sphereMeasure E)
      (fun y (_ : y ∈ E) => hnorm y)

/-- The same absolute V184 constant works for every actual nonmatching ordered
triple, every positive cutoff scale, and every real time including zero. -/
theorem outerCorrelation_localization_error_uniform :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m),
      ∀ (b : ShellIndex m) (i j : ShellIndex n),
      ¬ V158.outerProfileMatch n hn m hm b i j →
      ∀ ε : ℝ, 0 < ε → ∀ t : ℝ,
        ‖V177.outerCorrelation n hn m hm b i j t - localizedCompositeCorrelation n hn m hm b i j ε t‖ ≤
          K * ((m:ℝ)^8 * (n:ℝ)^8 * (2*ε)) ^ (1 / 3840 : ℝ) := by
  obtain ⟨K, hK, hbound⟩ := V184.actual_composite_sphere_small_gradient
  refine ⟨K, hK, ?_⟩
  intro n hn m hm b i j h ε hε t
  exact (outerCorrelation_localization_error n hn m hm b i j ε hε t).trans
    (hbound n hn m hm b i j h (2*ε) (by positivity))

end DesertOctavian.V187
