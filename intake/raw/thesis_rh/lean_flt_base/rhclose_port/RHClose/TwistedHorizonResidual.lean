import RHClose.TwistedCuspSynthesis
import RHClose.OctantEnergyProfile
import RHClose.PolyaSpectralGap

/-!+# Assemble the existing twisted prime, horizon Lévy and variance limits

The variance and archimedean limit theorems already exist in
`OctantVarianceProfile`, `OctantEnergyProfile`, and
`GoldenHorizonRelativeKernel`. This file composes them with the twisted cusp
V trace. It introduces no transport-match hypothesis or new RH consumer.

For each fixed positive cutoff R, the explicit finite residual has a proved
cofinal level limit. The resulting cutoff residual tends to the actual Weil
form as R tends to infinity. This is an iterated limit, not an assertion of
an arbitrary simultaneous diagonal limit. The prime term is connected to
two explicit positive Hilbert-valued syntheses in `TwistedCuspSynthesis`.
Positivity of the finite residual is not proved: its covariance is subtracted
from the prime and radial energies.
-/

namespace RHClose.TwistedHorizonResidual

open Filter MeasureTheory ProbabilityTheory
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.InvoluteQToP RHClose.BrandtEichlerTrace
open RHClose.TwistedVEdgeTrace RHClose.PrimePowerLabelSupport
open RHClose.TwistedCuspSynthesis
open RHClose.GoldenHorizonRelativeKernel
open RHClose.GoldenHorizonCovarianceQuadrature
open RHClose.OctantVarianceProfile RHClose.OctantEnergyProfile
open RHClose.WeightedJumpIdentity RHClose.PolyaPrimeEnergyLimit
open RHClose.PolyaLevyEnergyLimit RHClose.PolyaWeightedIdentity
open RHClose.PolyaProbability RHClose.PolyaSpectralGap
open RHClose.PolyaKernelComparisonObstruction
open scoped BigOperators Topology

noncomputable section

/-- The concrete finite expression built from the existing arithmetic and
horizon objects, all evaluated on the same window. It is not defined to be
positive and is not identified with an orientation square. -/
def finiteResidual {H p : ℕ} (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (R : ℝ) (f : ℝ → ℝ)
    (hfc : Continuous f) (hfs : HasCompactSupport f) (γ : ℝ) : ℝ :=
  twistedCuspTraceGram S M (primePowerLabels p) f hfc hfs γ +
    compactLowerHorizonPackingEnergy R p (levyTaper (1 / R) R) f -
    (1 / 8 : ℝ) * compactHorizonPairCovariance R p (polyaProfile R) f

/-- The existing residual in actual cusp-synthesis coordinates. The prime
term is a sum of cosine and sine synthesis squares on the same window;
the radial term and the subtracted covariance are retained exactly. -/
theorem finiteResidual_eq_synthesis
    {H p : ℕ} (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (R : ℝ) (f : ℝ → ℝ) (hfc : Continuous f)
    (hfs : HasCompactSupport f) (γ : ℝ) :
    finiteResidual S M R f hfc hfs γ =
      twistedCuspEnergy M (primePowerLabels p) f hfc hfs γ +
        compactLowerHorizonPackingEnergy R p (levyTaper (1 / R) R) f -
        (1 / 8 : ℝ) * compactHorizonPairCovariance R p (polyaProfile R) f := by
  rw [twistedCuspEnergy_eq_trace]
  rfl

/-- The already established continuum target at a fixed compact cutoff. -/
def cutoffResidual (R : ℝ) (f : ℝ → ℝ) : ℝ :=
  fullWeightedPrimeEnergy f +
    (∫ u in Set.Ioc (-R) R,
      levyTaper (1 / R) R u * (candidateKernel u * weightedJump Phi f u)) -
    (1 / 8 : ℝ) * compactLebesgueCovariance R (polyaProfile R) f

/-- First limit: all prime levels tend to infinity with R fixed. The three
inputs are the existing twisted cusp, moving-horizon, and covariance theorems.
No energy or variance matching assertion is added as a premise. -/
theorem finiteResidual_tendsto_cutoff
    {Hk pk : ℕ → ℕ} (S : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (M : ∀ k, HeckeEichlerMetric (S k)) (hH : ∀ k, 0 < Hk k)
    (hE : ∀ k, EichlerTraceTower (S k)) (hp : Tendsto pk atTop atTop)
    (γ : ℕ → ℝ) {R : ℝ} (hR : 0 < R)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto
      (fun k => finiteResidual (S k) (M k) R f hf.smooth.continuous
        (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) (γ k))
      atTop (nhds (cutoffResidual R f)) := by
  have hprime := twistedCuspEnergy_tendsto_fullPrime S M hH hE hp γ hx hf
  obtain ⟨hchi, hF, hFsupp, hFlo, hFhi⟩ :=
    levyTaper_profile hf (one_div_pos.mpr hR) R
  have harch := compactLowerHorizonPackingEnergy_tendsto_of_natCofinal hp hR.le
    (levyTaper (1 / R) R) f hchi hF hFsupp hFlo hFhi
  obtain ⟨h0, h1, h2⟩ := polyaProfile_compact hf R
  have hcov := compactHorizonPairCovariance_tendsto_of_natCofinal hp hR.le
    (polyaProfile R) f h0 h1 h2
  have hscaled : Tendsto
      (fun k => (1 / 8 : ℝ) *
        compactHorizonPairCovariance R (pk k) (polyaProfile R) f)
      atTop (nhds ((1 / 8 : ℝ) * compactLebesgueCovariance R (polyaProfile R) f)) :=
    tendsto_const_nhds.mul hcov
  simpa only [finiteResidual_eq_synthesis, cutoffResidual] using (hprime.add harch).sub hscaled

/-- Second limit: exhaust the established analytic cutoffs. The target is
the actual Weil form, with the exact variance coefficient 1/8. -/
theorem cutoffResidual_tendsto_weil
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto (fun R : ℝ => cutoffResidual R f) atTop
      (nhds (weilForm x (fun w => Phi w * f w))) := by
  have harch := levyTaper_integral_tendsto hx hf
  have hcov := compactLebesgueCovariance_polyaProfile_tendsto hx hf
  have hprime : Tendsto (fun _ : ℝ => fullWeightedPrimeEnergy f) atTop
      (nhds (fullWeightedPrimeEnergy f)) := tendsto_const_nhds
  have hscaled : Tendsto
      (fun R : ℝ => (1 / 8 : ℝ) * compactLebesgueCovariance R (polyaProfile R) f)
      atTop (nhds ((1 / 8 : ℝ) * variance f polyaMeasure)) :=
    tendsto_const_nhds.mul hcov
  have htarget : fullWeightedPrimeEnergy f + fullWeightedLevyEnergy f -
      (1 / 8 : ℝ) * variance f polyaMeasure =
      weilForm x (fun w => Phi w * f w) := by
    rw [weilForm_eq_energy_sub_variance hx hf]
    unfold polyaWeightedEnergy
    ring
  simpa only [cutoffResidual, htarget] using (hprime.add harch).sub hscaled

end

end RHClose.TwistedHorizonResidual

#print axioms RHClose.TwistedHorizonResidual.finiteResidual
#print axioms RHClose.TwistedHorizonResidual.finiteResidual_eq_synthesis
#print axioms RHClose.TwistedHorizonResidual.cutoffResidual
#print axioms RHClose.TwistedHorizonResidual.finiteResidual_tendsto_cutoff
#print axioms RHClose.TwistedHorizonResidual.cutoffResidual_tendsto_weil
