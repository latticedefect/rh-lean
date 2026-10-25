import RHClose.SupersingularTowerInput
import RHClose.TwistedHorizonFixedPairLimit

/-!
# The concrete supersingular carrier in the fixed-pair global limit

This instantiates RHClose's cofinal cusp and horizon comparison with the
actual FLT supersingular tower, Eichler metric, prime levels, and class
number rank bound. The only arithmetic input is the fixed-pair limit of
the V class error for this same concrete tower. The theorem does not
assert that input or positivity of the resulting Weil residual.
-/

namespace RHClose.SSCarrier

open Filter RiemannHypothesis
open RHClose.BrandtVEdgeTrace RHClose.TwistedVFixedPairLimit
open RHClose.TwistedHorizonResidual
open scoped Topology

noncomputable section

theorem finiteResidual_tendsto_cutoff_of_ssFixedPairs
    (gamma : ℕ → ℝ)
    (hfixed : ∀ i j : ℕ × ℕ,
      i ∈ ValidTooth → j ∈ ValidTooth →
      Tendsto (fun k => vClassError (towerSeq k) i.1 j.1 i.2 j.2)
        atTop (nhds 0))
    {R : ℝ} (hR : 0 < R)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto
      (fun k => finiteResidual (towerSeq k) (metricSeq k) R f
        hf.smooth.continuous
        (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf)
        (gamma k))
      atTop (nhds (cutoffResidual R f)) :=
  RHClose.TwistedHorizonFixedPairLimit.finiteResidual_tendsto_cutoff_of_fixedPairs_rank
    towerSeq metricSeq towerSeq_nonempty lvl_tendsto gamma 8
    (by norm_num) towerSeq_normalized_rank_le_eight hfixed hR hx hf

end
end RHClose.SSCarrier

#print axioms RHClose.SSCarrier.finiteResidual_tendsto_cutoff_of_ssFixedPairs
