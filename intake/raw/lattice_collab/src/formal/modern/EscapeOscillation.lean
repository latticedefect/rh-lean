import PhaseCutoff

/-! Smooth coordinate-rotation coefficients carrying the actual pair oscillation. -/
noncomputable section
open scoped BigOperators ContDiff Topology
open Filter
namespace DesertOctavian

def escapeRotationCoefficient (n : ℕ) (k l : VecZ) (ε : ℝ) (i j : Fin 8)
    (v : ClockEuclidean) : ℝ :=
  (v i * clockPhaseEscape n k l ε v j - v j * clockPhaseEscape n k l ε v i) / 2

theorem escapeRotationCoefficient_contDiff (n : ℕ) (k l : VecZ) (ε : ℝ) (i j : Fin 8) :
    ContDiff ℝ ∞ (escapeRotationCoefficient n k l ε i j) := by
  exact (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (clockPhaseEscape_contDiff n k l ε))).sub
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (clockPhaseEscape_contDiff n k l ε)))).div_const 2

theorem escapeRotationCoefficient_eventually_zero (n : ℕ) (k l : VecZ)
    (ε : ℝ) (hε : 0 < ε) (i j : Fin 8) (v : ClockEuclidean)
    (hv : orthonormalClockCrossGradientVector n k l v = 0) :
    escapeRotationCoefficient n k l ε i j =ᶠ[𝓝 v] 0 := by
  filter_upwards [clockPhaseCutoff_eventually_zero n k l ε hε v hv] with w hw
  have hV := clockPhaseEscape_zero_of_cutoff_zero n k l ε w hw
  simp [escapeRotationCoefficient, hV]

def escapeOscillation (n : ℕ) (k l : VecZ) (ε t : ℝ) (i j : Fin 8)
    (v : ClockEuclidean) : ℂ :=
  (escapeRotationCoefficient n k l ε i j v : ℂ) *
    Complex.exp (Complex.I * ((t * clockPairPhase n k l v : ℝ) : ℂ))

theorem escapeOscillation_eventually_zero (n : ℕ) (k l : VecZ)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) (i j : Fin 8) (v : ClockEuclidean)
    (hv : orthonormalClockCrossGradientVector n k l v = 0) :
    escapeOscillation n k l ε t i j =ᶠ[𝓝 v] 0 := by
  filter_upwards [escapeRotationCoefficient_eventually_zero n k l ε hε i j v hv] with w hw
  simp [escapeOscillation, hw]

theorem escapeOscillation_contDiff {n : ℕ} (hn : 1 ≤ n)
    {k l : VecZ} (hk : k ∈ shell n) (hl : l ∈ shell n)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) (i j : Fin 8) :
    ContDiff ℝ ∞ (escapeOscillation n k l ε t i j) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases hz : euclideanClockProfile n k v = 0 ∨ euclideanClockProfile n l v = 0
  · exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      (escapeOscillation_eventually_zero n k l ε hε t i j v
        (clockCrossGradient_zero_of_profile_zero hn hk hl v hz))
  · push_neg at hz
    have hp := clockPairPhase_contDiffAt n k l v hz.1 hz.2
    have ht : ContDiffAt ℝ ∞ (fun w : ClockEuclidean =>
        ((t * clockPairPhase n k l w : ℝ) : ℂ)) v :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp v (contDiffAt_const.mul hp)
    have he : ContDiffAt ℝ ∞ (fun w : ClockEuclidean =>
        Complex.exp (Complex.I * ((t * clockPairPhase n k l w : ℝ) : ℂ))) v :=
      (contDiffAt_const.mul ht).cexp
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp v
      (escapeRotationCoefficient_contDiff n k l ε i j).contDiffAt).mul he

/-- Actual ambient directional derivative of the complex rotation coefficient.
The first term differentiates its amplitude; the second is the original phase. -/
theorem escapeOscillation_fderiv (n : ℕ) (k l : VecZ) (ε t : ℝ) (i j : Fin 8)
    (v w : ClockEuclidean) (hk : euclideanClockProfile n k v ≠ 0)
    (hl : euclideanClockProfile n l v ≠ 0) :
    fderiv ℝ (escapeOscillation n k l ε t i j) v w =
      Complex.exp (Complex.I * ((t * clockPairPhase n k l v : ℝ) : ℂ)) *
        ((fderiv ℝ (escapeRotationCoefficient n k l ε i j) v w : ℝ) +
          Complex.I * (t : ℂ) * (escapeRotationCoefficient n k l ε i j v : ℂ) *
            (clockPairPhaseDifferential n k l v w : ℂ)) := by
  have ha := (escapeRotationCoefficient_contDiff n k l ε i j).differentiable
    (by norm_num) v |>.hasFDerivAt
  have hac := Complex.ofRealCLM.hasFDerivAt.comp v ha
  have hp := clockPairPhase_hasFDerivAt n k l v hk hl
  have ht := Complex.ofRealCLM.hasFDerivAt.comp v (hp.const_smul t)
  have he := (ht.const_smul Complex.I).cexp
  have hmul := hac.mul he
  rw [show fderiv ℝ (escapeOscillation n k l ε t i j) v = _ from hmul.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Function.comp_apply,
    Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem escapeRotationCoefficient_fderiv_zero_of_profile_zero {n : ℕ} (hn : 1 ≤ n)
    {k l : VecZ} (hk : k ∈ shell n) (hl : l ∈ shell n)
    (ε : ℝ) (hε : 0 < ε) (i j : Fin 8) (v : ClockEuclidean)
    (hv : euclideanClockProfile n k v = 0 ∨ euclideanClockProfile n l v = 0) :
    fderiv ℝ (escapeRotationCoefficient n k l ε i j) v = 0 := by
  have he := escapeRotationCoefficient_eventually_zero n k l ε hε i j v
    (clockCrossGradient_zero_of_profile_zero hn hk hl v hv)
  simpa only [fderiv_zero] using he.fderiv_eq (𝕜 := ℝ)

theorem escapeOscillation_fderiv_zero_of_profile_zero {n : ℕ} (hn : 1 ≤ n)
    {k l : VecZ} (hk : k ∈ shell n) (hl : l ∈ shell n)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) (i j : Fin 8) (v : ClockEuclidean)
    (hv : euclideanClockProfile n k v = 0 ∨ euclideanClockProfile n l v = 0) :
    fderiv ℝ (escapeOscillation n k l ε t i j) v = 0 := by
  have he := escapeOscillation_eventually_zero n k l ε hε t i j v
    (clockCrossGradient_zero_of_profile_zero hn hk hl v hv)
  simpa only [fderiv_zero] using he.fderiv_eq (𝕜 := ℝ)

end DesertOctavian

#print axioms DesertOctavian.escapeRotationCoefficient_contDiff
#print axioms DesertOctavian.escapeRotationCoefficient_eventually_zero
#print axioms DesertOctavian.escapeOscillation_eventually_zero
#print axioms DesertOctavian.escapeOscillation_contDiff
#print axioms DesertOctavian.escapeOscillation_fderiv
#print axioms DesertOctavian.escapeRotationCoefficient_fderiv_zero_of_profile_zero
#print axioms DesertOctavian.escapeOscillation_fderiv_zero_of_profile_zero
