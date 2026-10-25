import RHClose.SupersingularTowerInput
import RHClose.ClippedGlobalClose

/-!
# The FLT supersingular carrier in the existing clipped-wave consumer

`FLTBase.SSCarrier` constructs the tower and Eichler metric at every level in
its cofinal prime sequence.  This theorem supplies precisely those fields to
`ClippedGlobalClose`.  The coefficient map and its two same-window analytic
limits remain hypotheses; no RH conclusion is asserted without them.
-/

namespace RHClose.SSCarrierClose

open Filter ProbabilityTheory RiemannHypothesis
open RHClose.SSCarrier RHClose.ClippedGlobalClose
open RHClose.OrientationPhotonClip RHClose.LowerHorizonVariance
open RHClose.PolyaProbability RHClose.PolyaWeightedIdentity
open scoped Topology

noncomputable section

/-- Specialize the clipped complete-wave consumer to the actual supersingular
Brandt towers.  The same linear coefficient map occurs in both limits. -/
theorem riemannHypothesis_of_ssCarrier_limits
    (coefficient : (x : ℝ) → (k : ℕ) → (ℝ → ℝ) →ₗ[ℝ] (ℕ → ℝ))
    (htrace : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto
        (fun k => clippedCoherentTrace (towerSeq k) (metricSeq k)
          (coefficient x k f)) atTop
        (nhds (positivePolyaCovariance f)))
    (henergy : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto
        (fun k => clippedOrientationTrace (towerSeq k) (metricSeq k)
          (coefficient x k f)) atTop
        (nhds (polyaWeightedEnergy f))) :
    RiemannHypothesis.RiemannHypothesis :=
  riemannHypothesis_of_clippedCompleteWaveLimits {
    height := fun k => ssH (lvl k)
    level := lvl
    tower := towerSeq
    metric := metricSeq
    coefficient := coefficient
    carrier_nonempty := towerSeq_nonempty
    cofinal := lvl_tendsto
    coherent_tendsto := htrace
    orientation_tendsto := henergy
  }

end

end RHClose.SSCarrierClose

#print axioms RHClose.SSCarrierClose.riemannHypothesis_of_ssCarrier_limits
#print axioms RHClose.SSCarrier.towerSeq
#print axioms RHClose.SSCarrier.metricSeq
#print axioms RHClose.SSCarrier.towerSeq_nonempty
#print axioms RHClose.SSCarrier.lvl_tendsto
#check RHClose.SSCarrierClose.riemannHypothesis_of_ssCarrier_limits
