import PhaseDifferential
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Smooth localization of the actual pair phase, including its zero sets. -/
noncomputable section
open scoped BigOperators ContDiff Topology
open Set Filter
namespace DesertOctavian

def phaseUnitBump : ContDiffBump (0:ℝ) where
  rIn := 1
  rOut := 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def phaseScalarCutoff (u : ℝ) : ℝ := 1 - phaseUnitBump u
def phaseScalarQuotient (u : ℝ) : ℝ := phaseScalarCutoff u / u

theorem phaseScalarCutoff_contDiff : ContDiff ℝ ∞ phaseScalarCutoff :=
  contDiff_const.sub phaseUnitBump.contDiff

theorem phaseScalarCutoff_zero {u : ℝ} (hu : |u| ≤ 1) : phaseScalarCutoff u = 0 := by
  have hb := phaseUnitBump.one_of_mem_closedBall (x := u)
    (by simpa [Metric.mem_closedBall, Real.dist_eq, phaseUnitBump] using hu)
  simp [phaseScalarCutoff, hb]

theorem phaseScalarCutoff_one {u : ℝ} (hu : 4 ≤ |u|) : phaseScalarCutoff u = 1 := by
  have hb := phaseUnitBump.zero_of_le_dist (x := u)
    (by simpa [Real.dist_eq, phaseUnitBump] using hu)
  simp [phaseScalarCutoff, hb]

theorem phaseScalarCutoff_mem_Icc (u : ℝ) : phaseScalarCutoff u ∈ Icc (0:ℝ) 1 := by
  have hlo := phaseUnitBump.nonneg (x := u)
  have hhi := phaseUnitBump.le_one (x := u)
  constructor <;> unfold phaseScalarCutoff <;> linarith

theorem phaseScalarQuotient_contDiff : ContDiff ℝ ∞ phaseScalarQuotient := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : u = 0
  · subst u
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [phaseUnitBump.eventuallyEq_one] with v hv
    simp [phaseScalarQuotient, phaseScalarCutoff, hv]
  · exact phaseScalarCutoff_contDiff.contDiffAt.div contDiffAt_id hu

theorem phaseScalarQuotient_mul (u : ℝ) : u * phaseScalarQuotient u = phaseScalarCutoff u := by
  by_cases hu : u = 0
  · subst u
    simp [phaseScalarCutoff_zero (by norm_num : |(0:ℝ)| ≤ 1)]
  · unfold phaseScalarQuotient
    exact mul_div_cancel₀ _ hu

theorem clockCrossGradientVector_contDiff (n : ℕ) (k l : VecZ) :
    ContDiff ℝ ∞ (orthonormalClockCrossGradientVector n k l) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 8 => ℝ)).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  exact euclideanPolynomial_contDiff (orthonormalClockCrossGradient n k l i)

def phaseGradientRatio (n : ℕ) (k l : VecZ) (ε : ℝ) (v : ClockEuclidean) : ℝ :=
  ‖orthonormalClockCrossGradientVector n k l v‖^2 / ε^2

def clockPhaseCutoff (n : ℕ) (k l : VecZ) (ε : ℝ) (v : ClockEuclidean) : ℝ :=
  phaseScalarCutoff (phaseGradientRatio n k l ε v)

def clockPhaseEscape (n : ℕ) (k l : VecZ) (ε : ℝ) (v : ClockEuclidean) : ClockEuclidean :=
  (8 * euclideanClockProfile n k v * euclideanClockProfile n l v / ε^2 *
    phaseScalarQuotient (phaseGradientRatio n k l ε v)) •
      orthonormalClockCrossGradientVector n k l v

theorem phaseGradientRatio_contDiff (n : ℕ) (k l : VecZ) (ε : ℝ) :
    ContDiff ℝ ∞ (phaseGradientRatio n k l ε) :=
  ((contDiff_norm_sq ℝ).comp (clockCrossGradientVector_contDiff n k l)).div_const _

theorem clockPhaseCutoff_contDiff (n : ℕ) (k l : VecZ) (ε : ℝ) :
    ContDiff ℝ ∞ (clockPhaseCutoff n k l ε) :=
  phaseScalarCutoff_contDiff.comp (phaseGradientRatio_contDiff n k l ε)

theorem clockPhaseEscape_contDiff (n : ℕ) (k l : VecZ) (ε : ℝ) :
    ContDiff ℝ ∞ (clockPhaseEscape n k l ε) := by
  exact ((((contDiff_const.mul (euclideanClockProfile_contDiff n k)).mul
    (euclideanClockProfile_contDiff n l)).div_const _).mul
    (phaseScalarQuotient_contDiff.comp (phaseGradientRatio_contDiff n k l ε))).smul
    (clockCrossGradientVector_contDiff n k l)

theorem clockPhaseCutoff_zero (n : ℕ) (k l : VecZ) (ε : ℝ) (hε : 0 < ε)
    (v : ClockEuclidean) (hv : ‖orthonormalClockCrossGradientVector n k l v‖ ≤ ε) :
    clockPhaseCutoff n k l ε v = 0 := by
  apply phaseScalarCutoff_zero
  rw [abs_of_nonneg (by unfold phaseGradientRatio; positivity)]
  apply (div_le_one (sq_pos_of_pos hε)).mpr
  exact pow_le_pow_left₀ (norm_nonneg _) hv 2

theorem clockPhaseCutoff_one (n : ℕ) (k l : VecZ) (ε : ℝ) (hε : 0 < ε)
    (v : ClockEuclidean) (hv : 2*ε ≤ ‖orthonormalClockCrossGradientVector n k l v‖) :
    clockPhaseCutoff n k l ε v = 1 := by
  apply phaseScalarCutoff_one
  rw [abs_of_nonneg (by unfold phaseGradientRatio; positivity)]
  apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 2*ε) hv 2
  nlinarith

theorem clockPhaseCutoff_mem_Icc (n : ℕ) (k l : VecZ) (ε : ℝ) (v : ClockEuclidean) :
    clockPhaseCutoff n k l ε v ∈ Icc (0:ℝ) 1 := phaseScalarCutoff_mem_Icc _

theorem clockPhaseEscape_zero_of_cutoff_zero (n : ℕ) (k l : VecZ) (ε : ℝ)
    (v : ClockEuclidean) (hv : clockPhaseCutoff n k l ε v = 0) :
    clockPhaseEscape n k l ε v = 0 := by
  simp only [clockPhaseCutoff] at hv
  simp [clockPhaseEscape, phaseScalarQuotient, hv]

theorem clockPhaseCutoff_eventually_zero (n : ℕ) (k l : VecZ) (ε : ℝ) (hε : 0 < ε)
    (v : ClockEuclidean) (hv : orthonormalClockCrossGradientVector n k l v = 0) :
    clockPhaseCutoff n k l ε =ᶠ[𝓝 v] 0 := by
  have hnorm : ‖orthonormalClockCrossGradientVector n k l v‖ < ε := by simpa [hv] using hε
  have he : ∀ᶠ w in 𝓝 v, ‖orthonormalClockCrossGradientVector n k l w‖ < ε :=
    (continuous_orthonormalClockCrossGradientVector n k l).norm.continuousAt.eventually
      (gt_mem_nhds hnorm)
  filter_upwards [he] with w hw
  exact clockPhaseCutoff_zero n k l ε hε w hw.le

theorem clockPhaseEscape_inner_radial (n : ℕ) (k l : VecZ) (ε : ℝ) (v : ClockEuclidean) :
    inner ℝ v (clockPhaseEscape n k l ε v) = 0 := by
  rw [clockPhaseEscape, inner_smul_right, orthonormalClockCrossGradient_inner_radial, mul_zero]

/-- The globally smooth localized escape field differentiates the actual phase
exactly to its cutoff wherever the logarithmic phase is differentiable. -/
theorem clockPairPhaseDifferential_escape (n : ℕ) (k l : VecZ) (ε : ℝ) (hε : 0 < ε)
    (v : ClockEuclidean) (hk : euclideanClockProfile n k v ≠ 0)
    (hl : euclideanClockProfile n l v ≠ 0) :
    clockPairPhaseDifferential n k l v (clockPhaseEscape n k l ε v) =
      clockPhaseCutoff n k l ε v := by
  rw [clockPairPhaseDifferential_eq_crossGradient n k l v hk hl]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply,
    clockPhaseEscape, inner_smul_right, real_inner_self_eq_norm_sq]
  calc
    _ = phaseGradientRatio n k l ε v *
        phaseScalarQuotient (phaseGradientRatio n k l ε v) := by
      unfold phaseGradientRatio
      field_simp
    _ = _ := phaseScalarQuotient_mul _

/-- Literal exponential of the oriented pair phase, multiplied by the actual
cross-gradient cutoff. The formula remains total on profile zero sets. -/
def localizedPairOscillation (n : ℕ) (k l : VecZ) (ε t : ℝ)
    (v : ClockEuclidean) : ℂ :=
  (clockPhaseCutoff n k l ε v : ℂ) *
    Complex.exp (Complex.I * ((t * clockPairPhase n k l v : ℝ) : ℂ))

/-- Smoothness across profile zeros is proved by local vanishing of the cutoff;
it is not supplied as an assumption on the logarithm. -/
theorem localizedPairOscillation_contDiff {n : ℕ} (hn : 1 ≤ n)
    {k l : VecZ} (hk : k ∈ shell n) (hl : l ∈ shell n)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    ContDiff ℝ ∞ (localizedPairOscillation n k l ε t) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases hz : euclideanClockProfile n k v = 0 ∨ euclideanClockProfile n l v = 0
  · have hF := clockCrossGradient_zero_of_profile_zero hn hk hl v hz
    have he := clockPhaseCutoff_eventually_zero n k l ε hε v hF
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [he] with w hw
    simp [localizedPairOscillation, hw]
  · push_neg at hz
    have hp := clockPairPhase_contDiffAt n k l v hz.1 hz.2
    have ht : ContDiffAt ℝ ∞ (fun w : ClockEuclidean =>
        ((t * clockPairPhase n k l w : ℝ) : ℂ)) v :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp v (contDiffAt_const.mul hp)
    have he : ContDiffAt ℝ ∞ (fun w : ClockEuclidean =>
        Complex.exp (Complex.I * ((t * clockPairPhase n k l w : ℝ) : ℂ))) v :=
      (contDiffAt_const.mul ht).cexp
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp v
      (clockPhaseCutoff_contDiff n k l ε).contDiffAt).mul he

end DesertOctavian

#print axioms DesertOctavian.phaseScalarQuotient_contDiff
#print axioms DesertOctavian.clockPhaseCutoff_contDiff
#print axioms DesertOctavian.clockPhaseEscape_contDiff
#print axioms DesertOctavian.clockPhaseCutoff_zero
#print axioms DesertOctavian.clockPhaseCutoff_one
#print axioms DesertOctavian.clockPhaseCutoff_eventually_zero
#print axioms DesertOctavian.clockPhaseEscape_inner_radial
#print axioms DesertOctavian.clockPairPhaseDifferential_escape
#print axioms DesertOctavian.localizedPairOscillation_contDiff
