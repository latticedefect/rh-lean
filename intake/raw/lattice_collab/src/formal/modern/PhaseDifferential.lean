import PolynomialDifferential
import OscillatoryPairs

/-! Actual pair phase, its oriented analytic differential, and zero-set control. -/
noncomputable section
open scoped BigOperators ContDiff Topology
open MeasureTheory Set MvPolynomial
namespace DesertOctavian

def euclideanClockProfile (n : ℕ) (k : VecZ) : ClockEuclidean → ℝ :=
  euclideanPolynomial (orthonormalClockPolynomial n k)

def clockProfileDifferential (n : ℕ) (k : VecZ) (v : ClockEuclidean) :
    ClockEuclidean →L[ℝ] ℝ :=
  euclideanPolynomialDifferential (orthonormalClockPolynomial n k) v

theorem euclideanClockProfile_hasFDerivAt (n : ℕ) (k : VecZ) (v : ClockEuclidean) :
    HasFDerivAt (euclideanClockProfile n k) (clockProfileDifferential n k v) v :=
  euclideanPolynomial_hasFDerivAt _ _

theorem euclideanClockProfile_contDiff (n : ℕ) (k : VecZ) :
    ContDiff ℝ ∞ (euclideanClockProfile n k) := euclideanPolynomial_contDiff _

theorem euclideanClockProfile_nonneg {n : ℕ} (hn : 1 ≤ n)
    {k : VecZ} (hk : k ∈ shell n) (v : ClockEuclidean) :
    0 ≤ euclideanClockProfile n k v := by
  rw [euclideanClockProfile, euclideanPolynomial, orthonormalClockPolynomial_eval_physical hn hk]
  exact fieldNormPoly_nonneg _

theorem euclideanClockProfile_sphere (n : ℕ) (hn : 1 ≤ n) (k : ShellIndex n)
    (y : ClockSphere) :
    euclideanClockProfile n k.val y.val =
      sphereFieldNorm (sphereRotation (shellRotation n hn k) y) := by
  rw [euclideanClockProfile, euclideanPolynomial,
    orthonormalClockPolynomial_eval_sphereProfile hn k.property]
  rw [physicalVec_clockRotation hn k.property]
  rfl

/-- Actual polynomial profiles are globally nonnegative, so their derivatives
vanish at every zero by Fermat's theorem. -/
theorem clockProfileDifferential_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {k : VecZ} (hk : k ∈ shell n) (v : ClockEuclidean)
    (hv : euclideanClockProfile n k v = 0) : clockProfileDifferential n k v = 0 := by
  have hmin : IsLocalMin (euclideanClockProfile n k) v :=
    Filter.Eventually.of_forall (fun w => by rw [hv]; exact euclideanClockProfile_nonneg hn hk w)
  exact hmin.hasFDerivAt_eq_zero (euclideanClockProfile_hasFDerivAt n k v)

theorem clockProfile_pderiv_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {k : VecZ} (hk : k ∈ shell n) (v : ClockEuclidean)
    (hv : euclideanClockProfile n k v = 0) (i : Fin 8) :
    eval (fun j => v j) (pderiv i (orthonormalClockPolynomial n k)) = 0 := by
  have h := congrArg (fun f : ClockEuclidean →L[ℝ] ℝ => f (EuclideanSpace.single i 1))
    (clockProfileDifferential_eq_zero hn hk v hv)
  simpa only [clockProfileDifferential, euclideanPolynomialDifferential_single,
    ContinuousLinearMap.zero_apply] using h

theorem clockCrossGradient_zero_of_profile_zero {n : ℕ} (hn : 1 ≤ n)
    {k l : VecZ} (hk : k ∈ shell n) (hl : l ∈ shell n) (v : ClockEuclidean)
    (hv : euclideanClockProfile n k v = 0 ∨ euclideanClockProfile n l v = 0) :
    orthonormalClockCrossGradientVector n k l v = 0 := by
  ext i
  rw [orthonormalClockCrossGradientVector_apply]
  simp only [orthonormalClockCrossGradient, eval_sub, eval_mul]
  rcases hv with hv | hv
  · rw [clockProfile_pderiv_eq_zero hn hk v hv i]
    change _ * 0 - euclideanClockProfile n k v * _ = 0
    rw [hv]
    ring
  · rw [clockProfile_pderiv_eq_zero hn hl v hv i]
    change euclideanClockProfile n l v * _ - _ * 0 = 0
    rw [hv]
    ring

theorem clockProfiles_pos_of_crossGradient_ne_zero {n : ℕ} (hn : 1 ≤ n)
    {k l : VecZ} (hk : k ∈ shell n) (hl : l ∈ shell n) (v : ClockEuclidean)
    (hv : orthonormalClockCrossGradientVector n k l v ≠ 0) :
    0 < euclideanClockProfile n k v ∧ 0 < euclideanClockProfile n l v := by
  constructor
  · exact lt_of_le_of_ne (euclideanClockProfile_nonneg hn hk v)
      (fun h => hv (clockCrossGradient_zero_of_profile_zero hn hk hl v (Or.inl h.symm)))
  · exact lt_of_le_of_ne (euclideanClockProfile_nonneg hn hl v)
      (fun h => hv (clockCrossGradient_zero_of_profile_zero hn hk hl v (Or.inr h.symm)))

/-- Sign fixed by the actual overlap: conjugate the k clock, then multiply the l clock. -/
def clockPairPhase (n : ℕ) (k l : VecZ) (v : ClockEuclidean) : ℝ :=
  (1/8:ℝ) * (Real.log (euclideanClockProfile n k v) - Real.log (euclideanClockProfile n l v))

def clockPairPhaseDifferential (n : ℕ) (k l : VecZ) (v : ClockEuclidean) :
    ClockEuclidean →L[ℝ] ℝ :=
  (1/8:ℝ) • ((euclideanClockProfile n k v)⁻¹ • clockProfileDifferential n k v -
    (euclideanClockProfile n l v)⁻¹ • clockProfileDifferential n l v)

theorem clockPairPhase_hasFDerivAt (n : ℕ) (k l : VecZ) (v : ClockEuclidean)
    (hk : euclideanClockProfile n k v ≠ 0) (hl : euclideanClockProfile n l v ≠ 0) :
    HasFDerivAt (clockPairPhase n k l) (clockPairPhaseDifferential n k l v) v := by
  exact (((euclideanClockProfile_hasFDerivAt n k v).log hk).sub
    ((euclideanClockProfile_hasFDerivAt n l v).log hl)).const_smul (1/8:ℝ)

theorem clockCrossGradient_inner (n : ℕ) (k l : VecZ) (v w : ClockEuclidean) :
    inner ℝ (orthonormalClockCrossGradientVector n k l v) w =
      euclideanClockProfile n l v * clockProfileDifferential n k v w -
      euclideanClockProfile n k v * clockProfileDifferential n l v w := by
  simp only [PiLp.inner_apply, orthonormalClockCrossGradientVector_apply,
    RCLike.inner_apply, conj_trivial, orthonormalClockCrossGradient,
    eval_sub, eval_mul, clockProfileDifferential, euclideanPolynomialDifferential_apply,
    euclideanClockProfile, euclideanPolynomial, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- The exact Frechet differential is the Euclidean cross-gradient functional,
with the sign and factor prescribed by the original overlap integrand. -/
theorem clockPairPhaseDifferential_eq_crossGradient (n : ℕ) (k l : VecZ) (v : ClockEuclidean)
    (hk : euclideanClockProfile n k v ≠ 0) (hl : euclideanClockProfile n l v ≠ 0) :
    clockPairPhaseDifferential n k l v =
      (8 * euclideanClockProfile n k v * euclideanClockProfile n l v)⁻¹ •
        innerSL ℝ (orthonormalClockCrossGradientVector n k l v) := by
  ext w
  simp only [clockPairPhaseDifferential, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, smul_eq_mul, innerSL_apply_apply, clockCrossGradient_inner]
  field_simp

theorem clockPairPhase_hasFDerivAt_crossGradient (n : ℕ) (k l : VecZ) (v : ClockEuclidean)
    (hk : euclideanClockProfile n k v ≠ 0) (hl : euclideanClockProfile n l v ≠ 0) :
    HasFDerivAt (clockPairPhase n k l)
      ((8 * euclideanClockProfile n k v * euclideanClockProfile n l v)⁻¹ •
        innerSL ℝ (orthonormalClockCrossGradientVector n k l v)) v := by
  rw [← clockPairPhaseDifferential_eq_crossGradient n k l v hk hl]
  exact clockPairPhase_hasFDerivAt n k l v hk hl

theorem clockPairPhase_contDiffAt (n : ℕ) (k l : VecZ) (v : ClockEuclidean)
    (hk : euclideanClockProfile n k v ≠ 0) (hl : euclideanClockProfile n l v ≠ 0) :
    ContDiffAt ℝ ∞ (clockPairPhase n k l) v :=
  (((euclideanClockProfile_contDiff n k).contDiffAt.log hk).sub
    ((euclideanClockProfile_contDiff n l).contDiffAt.log hl)).const_smul (1/8:ℝ)

theorem actual_pair_integrand_eq_phase (n : ℕ) (hn : 1 ≤ n) (t : ℝ)
    (k l : ShellIndex n) (y : ClockSphere) :
    (starRingEnd ℂ) (sphereClock t (sphereRotation (shellRotation n hn k) y)) *
      sphereClock t (sphereRotation (shellRotation n hn l) y) =
      Complex.exp (Complex.I * ((t * clockPairPhase n k.val l.val y.val : ℝ) : ℂ)) := by
  unfold sphereClock phaseClock
  rw [← euclideanClockProfile_sphere n hn k y, ← euclideanClockProfile_sphere n hn l y]
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, clockPairPhase,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  push_cast
  ring

theorem pairOverlap_eq_phase_integral (n : ℕ) (hn : 1 ≤ n) (t : ℝ)
    (k l : ShellIndex n) :
    pairOverlap n hn t k l =
      ∫ y : ClockSphere, Complex.exp
        (Complex.I * ((t * clockPairPhase n k.val l.val y.val : ℝ) : ℂ)) ∂sphereMeasure := by
  unfold pairOverlap
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (actual_pair_integrand_eq_phase n hn t k l)

end DesertOctavian

#print axioms DesertOctavian.euclideanClockProfile_sphere
#print axioms DesertOctavian.clockProfileDifferential_eq_zero
#print axioms DesertOctavian.clockCrossGradient_zero_of_profile_zero
#print axioms DesertOctavian.clockProfiles_pos_of_crossGradient_ne_zero
#print axioms DesertOctavian.clockPairPhase_hasFDerivAt_crossGradient
#print axioms DesertOctavian.clockPairPhase_contDiffAt
#print axioms DesertOctavian.actual_pair_integrand_eq_phase
#print axioms DesertOctavian.pairOverlap_eq_phase_integral
