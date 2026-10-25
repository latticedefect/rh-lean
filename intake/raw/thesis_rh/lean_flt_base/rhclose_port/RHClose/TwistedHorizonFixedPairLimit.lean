import RHClose.TwistedVFixedPairLimit
import RHClose.TwistedHorizonResidual

/-!
# Residual cofinal limit from fixed Brandt pairs

The prime part uses the fixed-pair/Ward global limit; the archimedean
and covariance parts are exactly the established moving-level limits.
The resulting cutoff residual is the original one and its cutoff
exhaustion still tends to the Weil form.
-/

namespace RHClose.TwistedHorizonFixedPairLimit

open Filter MeasureTheory ProbabilityTheory
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.InvoluteQToP RHClose.TwistedHorizonResidual
open RHClose.TwistedVFixedPairLimit RHClose.TwistedVEdgeTrace
open RHClose.BrandtVEdgeTrace
open RHClose.PrimePowerLabelSupport
open RHClose.GoldenHorizonRelativeKernel
open RHClose.GoldenHorizonCovarianceQuadrature
open RHClose.OctantVarianceProfile RHClose.OctantEnergyProfile
open RHClose.WeightedJumpIdentity RHClose.PolyaPrimeEnergyLimit
open RHClose.PolyaLevyEnergyLimit RHClose.PolyaWeightedIdentity
open RHClose.PolyaProbability RHClose.PolyaSpectralGap
open scoped BigOperators Topology

noncomputable section

theorem finiteResidual_tendsto_cutoff_of_fixedPairs_rank
    {Hk pk : ℕ → ℕ} (S : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (M : ∀ k, HeckeEichlerMetric (S k)) (hH : ∀ k, 0 < Hk k)
    (hp : Tendsto pk atTop atTop)
    (gamma : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hRank : ∀ k, (12 / ((pk k : ℝ) - 1)) * Hk k ≤ C)
    (hfixed : ∀ i j : ℕ × ℕ,
      i ∈ ValidTooth → j ∈ ValidTooth →
      Tendsto (fun k => vClassError (S k) i.1 j.1 i.2 j.2)
        atTop (nhds 0))
    {R : ℝ} (hR : 0 < R)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto
      (fun k => finiteResidual (S k) (M k) R f hf.smooth.continuous
        (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf)
        (gamma k)) atTop (nhds (cutoffResidual R f)) := by
  have hprime := twistedCuspEnergy_tendsto_fullPrime_of_fixedPairs_rank
    S M hH hp gamma C hC hRank hfixed hx hf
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
      atTop (nhds ((1 / 8 : ℝ) *
        compactLebesgueCovariance R (polyaProfile R) f)) :=
    tendsto_const_nhds.mul hcov
  simpa only [finiteResidual_eq_synthesis, cutoffResidual] using
    (hprime.add harch).sub hscaled

end
end RHClose.TwistedHorizonFixedPairLimit

#print axioms RHClose.TwistedHorizonFixedPairLimit.finiteResidual_tendsto_cutoff_of_fixedPairs_rank
