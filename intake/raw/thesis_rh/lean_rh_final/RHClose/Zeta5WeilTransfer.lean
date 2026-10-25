import RHClose.Zeta5LevyKernel
import RHClose.ArchDominance
import RHClose.TwistedHorizonResidual

/-!
# The exact ζ(5) positive weight inside the complete Weil form

The existing integrability and summability theorems in LevyBilinear/LevyFloor
justify summing the exponential jump kernels inside the integral. Substituting
the cubic-tail identity gives the full archimedean jump energy in terms of
the ζ(5) proof's weight. The complete Weil identity retains the pole, constant
archimedean term and every prime-comb term. No positive sign is assumed for
their sum.
-/

namespace RHClose.Zeta5WeilTransfer

open MeasureTheory Set
open RiemannHypothesis RiemannHypothesis.LevyEnergy
open RHClose.Zeta5LevyKernel RHClose.PolyaKernelComparisonObstruction

noncomputable section

def jumpDefect (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  (∫ w, g w^2) - autocorr g u

private def jumpTerm (g : ℝ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  2 * Real.exp (-(2*(n : ℝ)+1/2)*u) * jumpDefect g u

private theorem jumpTerm_integrable {x : ℝ} (hx : 1 < x)
    {g : ℝ → ℝ} (hg : IsWindow x g) (n : ℕ) :
    IntegrableOn (jumpTerm g n) (Ioi 0) :=
  RHClose.LevyFloor.integrable_levy_integrand hx hg n

private theorem summable_jumpTerm_norm {x : ℝ} (hx : 1 < x)
    {g : ℝ → ℝ} (hg : IsWindow x g) :
    Summable (fun n : ℕ => ∫ u in Ioi (0 : ℝ), ‖jumpTerm g n u‖) := by
  have heq (n : ℕ) : (∫ u in Ioi (0 : ℝ), ‖jumpTerm g n u‖) = levyTerm g n := by
    unfold levyTerm
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    change ‖jumpTerm g n u‖ = jumpTerm g n u
    apply Real.norm_of_nonneg
    unfold jumpTerm jumpDefect
    exact mul_nonneg (by positivity) (sq_sub_autocorr_nonneg x hx g hg u)
  simp_rw [heq]
  exact RHClose.LevyFloor.summable_levyTerm hx hg

/-- The whole Lévy series is the integral of the existing closed-form
translation kernel, with the sum/integral interchange justified. -/
theorem levyEnergy_eq_kernel_integral {x : ℝ} (hx : 1 < x)
    {g : ℝ → ℝ} (hg : IsWindow x g) :
    levyEnergy g = ∫ u in Ioi (0 : ℝ), 2 * candidateKernel u * jumpDefect g u := by
  have h := integral_tsum_of_summable_integral_norm (jumpTerm_integrable hx hg)
    (summable_jumpTerm_norm hx hg)
  change levyEnergy g = ∫ u in Ioi (0 : ℝ), ∑' n : ℕ, jumpTerm g n u at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  unfold jumpTerm
  dsimp only
  rw [tsum_mul_right, tsum_mul_left,
    RHClose.Verification.LevyKernelSeries.tsum_levy_weight hu]

/-- The positive cubic-tail transform of the external moment weight. -/
def weightTail (u : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), 2*t^3/(t+u/Real.pi)^5 * weight (t+u/Real.pi)

theorem weightTail_pos {u : ℝ} (hu : 0 < u) : 0 < weightTail u := by
  unfold weightTail
  rw [cubic_tail_eq_bose (div_pos hu Real.pi_pos)]
  exact one_div_pos.mpr (sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (by positivity)))

def weightEnergy (g : ℝ → ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), 2 * Real.exp (3*u/2) * weightTail u * jumpDefect g u

/-- Exact all-window energy transfer, without any Taylor remainder. -/
theorem weightEnergy_eq_levyEnergy {x : ℝ} (hx : 1 < x)
    {g : ℝ → ℝ} (hg : IsWindow x g) : weightEnergy g = levyEnergy g := by
  rw [levyEnergy_eq_kernel_integral hx hg]
  unfold weightEnergy weightTail
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [candidateKernel_eq_weight_tail hu]
  ring

theorem weightEnergy_nonneg {x : ℝ} (hx : 1 < x)
    {g : ℝ → ℝ} (hg : IsWindow x g) : 0 ≤ weightEnergy g := by
  unfold weightEnergy
  apply setIntegral_nonneg measurableSet_Ioi
  intro u hu
  exact mul_nonneg
    (mul_nonneg (by positivity) (weightTail_pos hu).le)
    (sq_sub_autocorr_nonneg x hx g hg u)

/-- All terms of the actual Weil form are retained. The weight representation
alone does not decide the sign of the complete right-hand side. -/
theorem weilForm_eq_zeta5_weight {x : ℝ} (hx : 1 < x)
    {g : ℝ → ℝ} (hg : IsWindow x g) :
    weilForm x g = 2 * poleMoment g^2 + weightEnergy g +
      archKernel 0 * (∫ w, g w^2) - 2 * primeComb x g := by
  rw [weightEnergy_eq_levyEnergy hx hg]
  exact RHClose.ArchDominance.weilForm_eq_levy_form hx hg

/-- Put the ζ(5) weight into the existing radial residual itself. The
prime teeth and covariance are unchanged; the taper removes u ≤ 0. -/
theorem cutoffResidual_eq_zeta5_radial {R x : ℝ} (hR : 0 < R)
    {f : ℝ → ℝ} (hf : IsWindow x f) :
    RHClose.TwistedHorizonResidual.cutoffResidual R f =
      RHClose.PolyaPrimeEnergyLimit.fullWeightedPrimeEnergy f +
        (∫ u in Set.Ioc (-R) R,
          RHClose.OctantEnergyProfile.levyTaper (1/R) R u *
            (Real.exp (3*u/2) * weightTail u *
              RHClose.WeightedJumpIdentity.weightedJump
                RiemannHypothesis.PolyaKernel.Phi f u)) -
        (1/8 : ℝ) *
          RHClose.GoldenHorizonCovarianceQuadrature.compactLebesgueCovariance R
            (RHClose.OctantVarianceProfile.polyaProfile R) f := by
  unfold RHClose.TwistedHorizonResidual.cutoffResidual
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u _
  dsimp only
  by_cases hu : 0 < u
  · rw [candidateKernel_eq_weight_tail hu]
    rfl
  · have hzero := (RHClose.OctantEnergyProfile.levyTaper_profile
        hf (one_div_pos.mpr hR) R).1 u (le_of_not_gt hu)
    rw [hzero]
    simp

end
end RHClose.Zeta5WeilTransfer

#print axioms RHClose.Zeta5WeilTransfer.levyEnergy_eq_kernel_integral
#print axioms RHClose.Zeta5WeilTransfer.weightEnergy_eq_levyEnergy
#print axioms RHClose.Zeta5WeilTransfer.weilForm_eq_zeta5_weight
#print axioms RHClose.Zeta5WeilTransfer.cutoffResidual_eq_zeta5_radial
