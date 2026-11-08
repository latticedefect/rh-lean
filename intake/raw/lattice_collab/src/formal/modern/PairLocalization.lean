import PhaseCutoff
import SphereIntegration

namespace DesertOctavian
open MeasureTheory Filter Set

noncomputable def localizedPairOverlap (n : ℕ) (k l : VecZ) (ε t : ℝ) : ℂ :=
  ∫ y : ClockSphere, localizedPairOscillation n k l ε t y.val ∂sphereMeasure

/-- Cutting out the actual small-gradient set costs at most its probability. -/
theorem pairOverlap_localization_error (n : ℕ) (hn : 1 ≤ n)
    (k l : ShellIndex n) (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    ‖pairOverlap n hn t k l - localizedPairOverlap n k.val l.val ε t‖ ≤
      sphereMeasure.real (sphereGradientSublevel n k.val l.val (2*ε)) := by
  let a : ClockSphere → ℂ := fun y =>
    Complex.exp (Complex.I * ((t * clockPairPhase n k.val l.val y.val : ℝ) : ℂ))
  let b : ClockSphere → ℂ := fun y => localizedPairOscillation n k.val l.val ε t y.val
  let E := sphereGradientSublevel n k.val l.val (2*ε)
  have ha : Integrable a sphereMeasure :=
    (pairOverlap_integrable n hn t k l).congr
      (Eventually.of_forall (actual_pair_integrand_eq_phase n hn t k l))
  have hb : Integrable b sphereMeasure := sphere_continuous_integrable
    ((localizedPairOscillation_contDiff hn k.property l.property ε hε t).continuous.comp continuous_subtype_val)
  have hnorm (y : ClockSphere) : ‖a y-b y‖ ≤ 1 := by
    have hc := clockPhaseCutoff_mem_Icc n k.val l.val ε y.val
    have he : ‖a y‖ = 1 := by simp [a, Complex.norm_exp]
    have hfact : a y - b y =
        ((1-clockPhaseCutoff n k.val l.val ε y.val : ℝ) : ℂ) * a y := by
      simp only [b, localizedPairOscillation, a, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [hfact, norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith [hc.1, hc.2]
  have hzero (y : ClockSphere) (hy : y ∉ E) : a y-b y = 0 := by
    have hy' : 2*ε ≤ ‖orthonormalClockCrossGradientVector n k.val l.val y.val‖ :=
      (not_le.mp hy).le
    simp only [b, localizedPairOscillation,
      clockPhaseCutoff_one n k.val l.val ε hε y.val hy', Complex.ofReal_one, one_mul, a, sub_self]
  have hind : E.indicator (fun y => a y-b y) = (fun y => a y-b y) := by
    funext y
    by_cases hy : y ∈ E
    · simp only [Set.indicator_of_mem hy]
    · simp only [Set.indicator_of_notMem hy, hzero y hy]
  rw [pairOverlap_eq_phase_integral, localizedPairOverlap]
  change ‖(∫ y, a y ∂sphereMeasure) - ∫ y, b y ∂sphereMeasure‖ ≤ _
  rw [← integral_sub ha hb, ← hind,
    integral_indicator (measurableSet_sphereGradientSublevel n k.val l.val (2*ε))]
  simpa only [one_mul] using
    norm_setIntegral_le_of_norm_le_const (measure_lt_top sphereMeasure E)
      (fun y (_ : y ∈ E) => hnorm y)

/-- Uniform quantitative error of the actual smooth localization, with the
absolute constant inherited from the already proved sphere estimate. -/
theorem pairOverlap_localization_error_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 1 ≤ n) (k l : ShellIndex n),
      ¬ clockCollision k.val l.val → ∀ ε : ℝ, 0 < ε → ∀ t : ℝ,
      ‖pairOverlap n hn t k l - localizedPairOverlap n k.val l.val ε t‖ ≤
        C * ((n:ℝ)^8 * (2*ε))^(1/3840:ℝ) := by
  obtain ⟨C,hC,hbound⟩ := actual_sphere_small_gradient
  refine ⟨C,hC,?_⟩
  intro n hn k l hkl ε hε t
  exact (pairOverlap_localization_error n hn k l ε hε t).trans
    (hbound n hn k.val l.val k.property l.property hkl (2*ε) (by positivity))

end DesertOctavian
