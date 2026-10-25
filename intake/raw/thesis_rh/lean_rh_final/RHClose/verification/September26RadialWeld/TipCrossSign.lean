import RHClose.verification.September26RadialWeld.RadialEnergyCrossTerm
import RHClose.ClippedGlobalClose

/-!
What the tip `ClippedGlobalClose` demands of its forward/reflected cross trace,
for every coefficient map it accepts. Nothing here assumes either limit beyond
the two fields of `ClippedCompleteWaveLimits`, and nothing here asserts RH.

On every window the cross trace `tr(F R)` must converge to `(Var/4 - E)/2`.
On a window with `E > Var/4` it is therefore eventually negative, equivalently
the difference packet `F - R` eventually out-norms the coherent packet `F + R`.
Receipt 04_substrate/sage/228 measures `E/Var = 0.270, 0.326` for
`bump(w/log 2)cos(Kw)`, `K = 32, 64` (computation-grade, not certified).

Reuse: `RadialEnergyCrossTerm.orientation_tendsto_iff_cross_of_coherent`,
`OrientationPhotonClip.clipped_orientation_defect_eq_half_difference`,
`LowerHorizonVariance.four_positivePolyaCovariance_eq_variance`, and Mathlib's
`Filter.Tendsto.eventually` with `gt_mem_nhds`.
-/

namespace RHClose.Verification.September26RadialWeld

open Filter
open scoped Topology
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.InvoluteQToP RHClose.OrientationPhotonClip
open RHClose.LowerHorizonVariance RHClose.PolyaProbability
open RHClose.PolyaWeightedIdentity RHClose.ClippedGlobalClose
open ProbabilityTheory

noncomputable section

/-- Every tip instance fixes the limit of its cross trace on every window. -/
theorem tip_cross_tendsto (L : ClippedCompleteWaveLimits)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto (fun k => clippedCrossTrace (L.tower k) (L.metric k)
        (L.coefficient x k f)) atTop
      (nhds ((variance f polyaMeasure / 4 - polyaWeightedEnergy f) / 2)) := by
  have h := (orientation_tendsto_iff_cross_of_coherent L.tower L.metric
    (fun k => L.coefficient x k f) (positivePolyaCovariance f)
    (polyaWeightedEnergy f) (L.coherent_tendsto x hx f hf)).mp
    (L.orientation_tendsto x hx f hf)
  have hvar := four_positivePolyaCovariance_eq_variance hf
  have hC : positivePolyaCovariance f = variance f polyaMeasure / 4 := by
    linarith
  rwa [hC] at h

/-- On a window whose Pólya energy exceeds a quarter of its variance, every
tip instance has a strictly negative forward/reflected cross trace at all
large levels. -/
theorem tip_cross_eventually_neg (L : ClippedCompleteWaveLimits)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f)
    (hE : variance f polyaMeasure / 4 < polyaWeightedEnergy f) :
    ∀ᶠ k in atTop, clippedCrossTrace (L.tower k) (L.metric k)
      (L.coefficient x k f) < 0 :=
  (tip_cross_tendsto L hx hf).eventually (gt_mem_nhds (by linarith))

variable {H p : ℕ} (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)

/-- Finite identity: the coherent square is the difference square plus four
cross traces. -/
theorem clippedCoherentTrace_eq_difference_add_cross (d : ℕ → ℝ) :
    clippedCoherentTrace S M d =
      Matrix.trace
        ((clippedForwardOperator S M d - clippedReflectedOperator S M d) *
         (clippedForwardOperator S M d - clippedReflectedOperator S M d)) +
      4 * clippedCrossTrace S M d := by
  have h1 := clipped_orientation_defect_eq_half_difference S M d
  have h2 := clippedOrientationTrace_eq_coherent_sub_cross S M d
  linarith

/-- Same statement in operator form: on such a window the difference of the
two clipped orientations eventually has strictly larger Hilbert-Schmidt
square than their sum. -/
theorem tip_difference_eventually_exceeds_coherent (L : ClippedCompleteWaveLimits)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f)
    (hE : variance f polyaMeasure / 4 < polyaWeightedEnergy f) :
    ∀ᶠ k in atTop,
      clippedCoherentTrace (L.tower k) (L.metric k) (L.coefficient x k f) <
        Matrix.trace
          ((clippedForwardOperator (L.tower k) (L.metric k) (L.coefficient x k f) -
              clippedReflectedOperator (L.tower k) (L.metric k) (L.coefficient x k f)) *
           (clippedForwardOperator (L.tower k) (L.metric k) (L.coefficient x k f) -
              clippedReflectedOperator (L.tower k) (L.metric k) (L.coefficient x k f))) := by
  filter_upwards [tip_cross_eventually_neg L hx hf hE] with k hk
  rw [clippedCoherentTrace_eq_difference_add_cross]
  linarith

end
end RHClose.Verification.September26RadialWeld

#print axioms RHClose.Verification.September26RadialWeld.tip_cross_tendsto
#print axioms RHClose.Verification.September26RadialWeld.tip_cross_eventually_neg
#print axioms RHClose.Verification.September26RadialWeld.clippedCoherentTrace_eq_difference_add_cross
#print axioms RHClose.Verification.September26RadialWeld.tip_difference_eventually_exceeds_coherent
