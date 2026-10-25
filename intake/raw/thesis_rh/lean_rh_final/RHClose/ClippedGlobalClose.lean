import RHClose.OrientationPhotonClip
import RHClose.LowerHorizonVariance
import RHClose.HouseholderHorizonLift
import RHClose.CoherentHouseholderSplit
import RHClose.PolyaSpectralGap

/-!
# Corrected global complete-wave close after clipping both photons

At each outer prime level the same coefficient map builds both complete
orientations from every inner prime and prime-power tooth.  The canonical
Eichler photon projector is applied to each orientation *after assembly and
before squaring*.  The finite parallelogram theorem then pays half of the
clipped coherent trace.  Evenness makes the positive-half Pólya covariance
exactly one quarter of full Pólya variance, so the limit coefficient is
`(1/2)(1/4)=1/8` without treating the two unbalanced class reflections as
independent color-half swaps.

The two same-coefficient cofinal comparisons below are genuine arithmetic
inputs.  This file does not construct them or claim RH unconditionally.
-/

namespace RHClose.ClippedGlobalClose

open Filter ProbabilityTheory
open scoped Topology
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.InvoluteQToP RHClose.OrientationPhotonClip
open RHClose.LowerHorizonVariance RHClose.PolyaProbability
open RHClose.PolyaWeightedIdentity RHClose.PolyaSpectralGap
open RHClose.HouseholderHorizonLift
open RHClose.CoherentHouseholderSplit

noncomputable section

/-- One complete through-level coefficient map is used on both sides of the
corrected RH comparison.  The level family may include non-golden primes. -/
structure ClippedCompleteWaveLimits where
  height : ℕ → ℕ
  level : ℕ → ℕ
  tower : (k : ℕ) → InvolutedHeckeTower (height k) (level k)
  metric : (k : ℕ) → HeckeEichlerMetric (tower k)
  coefficient : (x : ℝ) → (k : ℕ) → (ℝ → ℝ) →ₗ[ℝ] (ℕ → ℝ)
  carrier_nonempty : ∀ k, 0 < height k
  cofinal : Tendsto level atTop atTop
  coherent_tendsto : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
    Tendsto
      (fun k => clippedCoherentTrace (tower k) (metric k)
        (coefficient x k f)) atTop
      (nhds (positivePolyaCovariance f))
  orientation_tendsto : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
    Tendsto
      (fun k => clippedOrientationTrace (tower k) (metric k)
        (coefficient x k f)) atTop
      (nhds (polyaWeightedEnergy f))

/-- Under the two genuine same-wave transfer limits, the entire Pólya
gap defect is the limit of one explicit nonnegative orientation square.
This identifies the needed global object without asserting its limit. -/
theorem polyaGapDefect_eq_orientationSquare_limit
    (L : ClippedCompleteWaveLimits)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto
      (fun k => (1 / 2 : ℝ) * Matrix.trace
        ((clippedForwardOperator (L.tower k) (L.metric k)
              (L.coefficient x k f) -
            clippedReflectedOperator (L.tower k) (L.metric k)
              (L.coefficient x k f)) *
         (clippedForwardOperator (L.tower k) (L.metric k)
              (L.coefficient x k f) -
            clippedReflectedOperator (L.tower k) (L.metric k)
              (L.coefficient x k f)))) atTop
      (nhds (polyaWeightedEnergy f -
        (1 / 8 : ℝ) * variance f polyaMeasure)) := by
  have hcoh : Tendsto
      (fun k => (1 / 2 : ℝ) *
        clippedCoherentTrace (L.tower k) (L.metric k)
          (L.coefficient x k f)) atTop
      (nhds ((1 / 2 : ℝ) * positivePolyaCovariance f)) :=
    tendsto_const_nhds.mul (L.coherent_tendsto x hx f hf)
  have h := (L.orientation_tendsto x hx f hf).sub hcoh
  have hvar := four_positivePolyaCovariance_eq_variance hf
  have htarget : polyaWeightedEnergy f -
      (1 / 8 : ℝ) * variance f polyaMeasure =
      polyaWeightedEnergy f -
        (1 / 2 : ℝ) * positivePolyaCovariance f := by
    rw [← hvar]
    ring
  rw [htarget]
  simpa only [← clipped_orientation_defect_eq_half_difference] using h

/-- The exact finite clipped-wave inequality passes to the global Pólya
`1/8` gap using the positive-half-line covariance identity. -/
theorem sharpGap_of_clippedCompleteWaveLimits
    (L : ClippedCompleteWaveLimits) : SharpGap := by
  intro x hx f hf
  have hfinite : ∀ k : ℕ,
      (1 / 2 : ℝ) *
          clippedCoherentTrace (L.tower k) (L.metric k)
            (L.coefficient x k f) ≤
        clippedOrientationTrace (L.tower k) (L.metric k)
          (L.coefficient x k f) := by
    intro k
    exact half_clippedCoherentTrace_le_orientation
      (L.tower k) (L.metric k) (L.coefficient x k f)
  have hleft : Tendsto
      (fun k => (1 / 2 : ℝ) *
        clippedCoherentTrace (L.tower k) (L.metric k)
          (L.coefficient x k f)) atTop
      (nhds ((1 / 2 : ℝ) * positivePolyaCovariance f)) :=
    tendsto_const_nhds.mul (L.coherent_tendsto x hx f hf)
  have hlimit : (1 / 2 : ℝ) * positivePolyaCovariance f ≤
      polyaWeightedEnergy f :=
    le_of_tendsto_of_tendsto hleft
      (L.orientation_tendsto x hx f hf) (Eventually.of_forall hfinite)
  have hvariance := four_positivePolyaCovariance_eq_variance hf
  linarith

/-- This is a conditional global RH consumer, with the only remaining
premises displayed as same-window cofinal comparisons above. -/
theorem riemannHypothesis_of_clippedCompleteWaveLimits
    (L : ClippedCompleteWaveLimits) :
    RiemannHypothesis.RiemannHypothesis :=
  sharpGap_iff_rh.mp (sharpGap_of_clippedCompleteWaveLimits L)

/-- The concrete Householder V-to-T window map fills the coefficient field
of the corrected global close. The inverse horizon-amplitude sum preserves
the intended coherent packet exactly, and the Brandt normalization is applied
before squaring. This supersedes the unpreconditioned candidate in this
consumer; both same-map cofinal limits remain unproved hypotheses. -/
theorem riemannHypothesis_of_coherentHouseholder_limits
    (Hk pk : ℕ → ℕ)
    (Sk : (k : ℕ) → InvolutedHeckeTower (Hk k) (pk k))
    (Mk : (k : ℕ) → HeckeEichlerMetric (Sk k))
    (R epsilon : ℝ → ℕ → ℝ)
    (hH : ∀ k, 0 < Hk k)
    (hp : Tendsto pk atTop atTop)
    (htrace : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto
        (fun k => clippedCoherentTrace (Sk k) (Mk k)
          (coherentHouseholderCoefficient (pk k) (R x k)
            (epsilon x k) f)) atTop
        (nhds (positivePolyaCovariance f)))
    (henergy : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto
        (fun k => clippedOrientationTrace (Sk k) (Mk k)
          (coherentHouseholderCoefficient (pk k) (R x k)
            (epsilon x k) f)) atTop
        (nhds (polyaWeightedEnergy f))) :
    RiemannHypothesis.RiemannHypothesis :=
  riemannHypothesis_of_clippedCompleteWaveLimits {
    height := Hk
    level := pk
    tower := Sk
    metric := Mk
    coefficient := fun x k => coherentHouseholderCoefficient
      (pk k) (R x k) (epsilon x k)
    carrier_nonempty := hH
    cofinal := hp
    coherent_tendsto := htrace
    orientation_tendsto := henergy
  }

end

end RHClose.ClippedGlobalClose

#print axioms RHClose.ClippedGlobalClose.sharpGap_of_clippedCompleteWaveLimits
#print axioms RHClose.ClippedGlobalClose.polyaGapDefect_eq_orientationSquare_limit
#print axioms RHClose.ClippedGlobalClose.riemannHypothesis_of_clippedCompleteWaveLimits
#print axioms RHClose.ClippedGlobalClose.riemannHypothesis_of_coherentHouseholder_limits
