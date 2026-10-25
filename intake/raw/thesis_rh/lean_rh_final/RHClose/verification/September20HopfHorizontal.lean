import RHClose.PolyaSpectralGap
import RHClose.GoldenWeylVarianceDensity
import Mathlib.Analysis.Complex.RealDeriv

/-!
The moving Hopf horizontal projection in the global window Hilbert space
L2(polyaMeasure; C). The density is absorbed into the measure, so a phase
state has norm one. In Lebesgue coordinates it is sqrt(polyaDensity) times
the phase state. This is not an identification of that infinite-dimensional
carrier with the auxiliary C4 cell or the finite Brandt class module.

The window phase velocity is projected against the CURRENT state, not a
fixed photon vector. Its squared horizontal norm is the existing variance.
No comparison with the full prime-plus-radial energy is assumed or proved.
-/

namespace RHClose.Verification.HopfHorizontal

open MeasureTheory ProbabilityTheory Complex
open RHClose.PolyaProbability RHClose.PolyaSpectralGap
open RHClose.PolyaWeightedIdentity
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open scoped ComplexConjugate ENNReal

noncomputable section

def phaseState (theta : ℝ → ℝ) (w : ℝ) : ℂ :=
  Complex.exp (Complex.I * (theta w : ℂ))

theorem phaseState_normSq (theta : ℝ → ℝ) (w : ℝ) :
    Complex.normSq (phaseState theta w) = 1 := by
  rw [Complex.normSq_eq_norm_sq, phaseState, Complex.norm_exp]
  simp

theorem phaseState_conj_mul (theta : ℝ → ℝ) (w : ℝ) :
    conj (phaseState theta w) * phaseState theta w = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, phaseState_normSq]
  norm_num

theorem phaseState_unit (theta : ℝ → ℝ) :
    (∫ w, Complex.normSq (phaseState theta w) ∂polyaMeasure) = 1 := by
  simp only [phaseState_normSq]
  simp

/-- Measurable unit phase states are actual Hilbert-space states. The
stronger continuous-phase condition suffices for all phases used here. -/
theorem phaseState_memLp {theta : ℝ → ℝ} (htheta : Continuous theta)
    (p : ℝ≥0∞) : MemLp (phaseState theta) p polyaMeasure := by
  have hc : Continuous (phaseState theta) := by
    unfold phaseState
    fun_prop
  apply MemLp.of_bound hc.aestronglyMeasurable 1
  filter_upwards with w
  simp [phaseState, Complex.norm_exp]

def phaseVelocity (theta f : ℝ → ℝ) (w : ℝ) : ℂ :=
  Complex.I * (f w : ℂ) * phaseState theta w

/-- This is genuinely the derivative of the phase lift in the window
direction, not merely a vector named as a tangent. -/
theorem phaseState_hasDerivAt (theta f : ℝ → ℝ) (w t : ℝ) :
    HasDerivAt (fun s : ℝ => phaseState (fun v => theta v + s * f v) w)
      (phaseVelocity (fun v => theta v + t * f v) f w) t := by
  have h := (((hasDerivAt_id t).mul_const (f w)).const_add (theta w)).ofReal_comp
  have he := (h.const_mul Complex.I).cexp
  simpa [phaseState, phaseVelocity, mul_comm, mul_left_comm, mul_assoc] using he

/-- The scalar connection coefficient <psi, velocity> at the moving state. -/
def connection (theta f : ℝ → ℝ) : ℂ :=
  ∫ w, conj (phaseState theta w) * phaseVelocity theta f w ∂polyaMeasure

theorem connection_eq_mean (theta f : ℝ → ℝ) :
    connection theta f = Complex.I * ((∫ w, f w ∂polyaMeasure) : ℝ) := by
  have hp : ∀ w, conj (phaseState theta w) * phaseVelocity theta f w =
      Complex.I * (f w : ℂ) := by
    intro w
    unfold phaseVelocity
    calc
      _ = (Complex.I * (f w : ℂ)) *
          (conj (phaseState theta w) * phaseState theta w) := by ring
      _ = _ := by rw [phaseState_conj_mul, mul_one]
  simp only [connection, hp]
  rw [integral_const_mul, integral_complex_ofReal]

/-- Removing the complex line through the current state removes the common
phase direction of this tangent. The radial component is already zero. -/
def horizontalVelocity (theta f : ℝ → ℝ) (w : ℝ) : ℂ :=
  phaseVelocity theta f w - phaseState theta w * connection theta f

theorem horizontalVelocity_eq_centered (theta f : ℝ → ℝ) (w : ℝ) :
    horizontalVelocity theta f w =
      Complex.I * ((f w - ∫ v, f v ∂polyaMeasure : ℝ) : ℂ) * phaseState theta w := by
  rw [horizontalVelocity, phaseVelocity, connection_eq_mean]
  push_cast
  ring

theorem horizontalVelocity_normSq (theta f : ℝ → ℝ) (w : ℝ) :
    Complex.normSq (horizontalVelocity theta f w) =
      (f w - ∫ v, f v ∂polyaMeasure) ^ 2 := by
  rw [horizontalVelocity_eq_centered]
  simp only [Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal,
    phaseState_normSq, one_mul, mul_one]
  ring

/-- The projected phase velocity belongs to the same actual L2 carrier. -/
theorem horizontalVelocity_memLp {theta f : ℝ → ℝ}
    (htheta : Continuous theta) (hf : MemLp f 2 polyaMeasure) :
    MemLp (horizontalVelocity theta f) 2 polyaMeasure := by
  have hcenter : MemLp (fun w => f w - ∫ v, f v ∂polyaMeasure) 2 polyaMeasure :=
    hf.sub (memLp_const _)
  have hcomplex : MemLp
      (fun w => Complex.I * ((f w - ∫ v, f v ∂polyaMeasure : ℝ) : ℂ))
      2 polyaMeasure := hcenter.ofReal.const_mul Complex.I
  have hmul : MemLp
      (fun w => phaseState theta w *
        (Complex.I * ((f w - ∫ v, f v ∂polyaMeasure : ℝ) : ℂ))) 2 polyaMeasure :=
    hcomplex.mul' (phaseState_memLp htheta ∞)
  have heq : horizontalVelocity theta f =
      (fun w => phaseState theta w *
        (Complex.I * ((f w - ∫ v, f v ∂polyaMeasure : ℝ) : ℂ))) := by
    funext w
    rw [horizontalVelocity_eq_centered]
    ring
  rw [heq]
  exact hmul

/-- The projected tangent is orthogonal to the current state. -/
theorem horizontalVelocity_orthogonal (theta : ℝ → ℝ)
    {f : ℝ → ℝ} (hf : Integrable f polyaMeasure) :
    (∫ w, conj (phaseState theta w) * horizontalVelocity theta f w ∂polyaMeasure) = 0 := by
  have hp : ∀ w, conj (phaseState theta w) * horizontalVelocity theta f w =
      Complex.I * ((f w - ∫ v, f v ∂polyaMeasure : ℝ) : ℂ) := by
    intro w
    rw [horizontalVelocity_eq_centered]
    calc
      _ = (Complex.I * ((f w - ∫ v, f v ∂polyaMeasure : ℝ) : ℂ)) *
          (conj (phaseState theta w) * phaseState theta w) := by ring
      _ = _ := by rw [phaseState_conj_mul, mul_one]
  simp only [hp]
  rw [integral_const_mul, integral_complex_ofReal,
    integral_sub hf (integrable_const _)]
  simp

/-- Global horizontal norm, for the actual Pólya probability measure and
every square-integrable window profile. This does not use RH. -/
theorem horizontal_norm_eq_variance (theta : ℝ → ℝ)
    {f : ℝ → ℝ} (hf : MemLp f 2 polyaMeasure) :
    (∫ w, Complex.normSq (horizontalVelocity theta f w) ∂polyaMeasure) =
      variance f polyaMeasure := by
  simp only [horizontalVelocity_normSq]
  exact (variance_eq_integral hf.aestronglyMeasurable.aemeasurable).symm

/-- Transporting both state and tangent keeps the connection-corrected
velocity covariant under any additional point-dependent unit phase. -/
theorem horizontalVelocity_phase_transport (theta eta f : ℝ → ℝ) (w : ℝ) :
    horizontalVelocity (fun v => theta v + eta v) f w =
      phaseState eta w * horizontalVelocity theta f w := by
  simp only [horizontalVelocity_eq_centered, phaseState, Complex.ofReal_add,
    mul_add, Complex.exp_add]
  ring

/-- The all-window Weil residual in the actual horizontal-tangent
coordinates. This rewrites the target; it does not give its sign. -/
theorem weilForm_eq_energy_sub_horizontal
    (theta : ℝ → ℝ) {x : ℝ} (hx : 1 < x)
    {f : ℝ → ℝ} (hf : IsWindow x f) :
    weilForm x (fun w => Phi w * f w) = polyaWeightedEnergy f -
      (1 / 8 : ℝ) * ∫ w, Complex.normSq (horizontalVelocity theta f w) ∂polyaMeasure := by
  rw [horizontal_norm_eq_variance theta (window_memLp_polyaMeasure hf)]
  exact weilForm_eq_energy_sub_variance hx hf

end

end RHClose.Verification.HopfHorizontal

#print axioms RHClose.Verification.HopfHorizontal.phaseState
#print axioms RHClose.Verification.HopfHorizontal.phaseState_normSq
#print axioms RHClose.Verification.HopfHorizontal.phaseState_conj_mul
#print axioms RHClose.Verification.HopfHorizontal.phaseVelocity
#print axioms RHClose.Verification.HopfHorizontal.connection
#print axioms RHClose.Verification.HopfHorizontal.horizontalVelocity
#print axioms RHClose.Verification.HopfHorizontal.horizontalVelocity_eq_centered
#print axioms RHClose.Verification.HopfHorizontal.horizontalVelocity_normSq
#print axioms RHClose.Verification.HopfHorizontal.phaseState_hasDerivAt
#print axioms RHClose.Verification.HopfHorizontal.phaseState_unit
#print axioms RHClose.Verification.HopfHorizontal.phaseState_memLp
#print axioms RHClose.Verification.HopfHorizontal.connection_eq_mean
#print axioms RHClose.Verification.HopfHorizontal.horizontalVelocity_orthogonal
#print axioms RHClose.Verification.HopfHorizontal.horizontalVelocity_memLp
#print axioms RHClose.Verification.HopfHorizontal.horizontal_norm_eq_variance
#print axioms RHClose.Verification.HopfHorizontal.horizontalVelocity_phase_transport
#print axioms RHClose.Verification.HopfHorizontal.weilForm_eq_energy_sub_horizontal
