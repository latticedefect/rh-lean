import RHClose.verification.September26RadialWeld.RadialEnergyCrossTerm

/-!
The coefficient in the radial/orientation identity is now the actual
`coherentHouseholderCoefficient` consumed by `ClippedGlobalClose`, including
the Brandt normalization, the inverse amplitude and the factor `sqrt 2`.
No energy or covariance convergence is assumed here.

Corpus reductions searched before this weld: finite Gram / orthogonal
projection / quadratic form across SpherePacking, ClassicalRH,
RiemannHypothesis and PrimeNumberTheoremAnd. Analytic radial reduction:
SpherePacking.ForMathlib.IntegrablePowMulExp, through Zeta5LevyKernel.
Finite reduction: HouseholderHorizonLift and CuspVOrientation.
-/

namespace RHClose.Verification.September26RadialWeld

open Matrix
open RHClose.InvoluteQToP RHClose.HouseholderHorizonLift
open RHClose.CoherentHouseholderSplit RHClose.CuspVOrientation
open RHClose.OrientationPhotonClip RHClose.BrandtVPhotonSplit
open RHClose.PrimePowerLabelSupport
open RHClose.GoldenHorizonRelativeKernel
open scoped BigOperators

noncomputable section

/-- The literal V coefficients of the coherent-preserving Householder map. -/
def canonicalCoherentVCoefficient (P : ℕ) (R epsilon : ℝ) (f : ℝ → ℝ) :
    lowerPrimePowerLabels P R → ℝ :=
  (brandtTraceAmplitude P * Real.sqrt 2) •
    householderVCoefficient (lowerShellWeight P R epsilon)
      (fun qa : lowerPrimePowerLabels P R => vMass qa.1)
      (shellEvaluation P (fun qa : lowerPrimePowerLabels P R => qa.1) f)

/-- Complete orientation energy for the actual consumer coefficient map,
with the lower-tooth correction and all cross terms retained in its square. -/
theorem clippedOrientationTrace_coherentHouseholder
    {H P : ℕ} (S : InvolutedHeckeTower H P) (M : HeckeEichlerMetric S)
    (hH : 0 < H) (R epsilon : ℝ) (f : ℝ → ℝ) :
    clippedOrientationTrace S M
        (coherentHouseholderCoefficient P R epsilon f) =
      (1 / 2 : ℝ) * Matrix.trace
        ((∑ qa : lowerPrimePowerLabels P R,
            canonicalCoherentVCoefficient P R epsilon f qa •
              cuspPacketV M qa.1.1 qa.1.2) *
         (∑ qa : lowerPrimePowerLabels P R,
            canonicalCoherentVCoefficient P R epsilon f qa •
              cuspPacketV M qa.1.1 qa.1.2)) +
      (1 / 2 : ℝ) * Matrix.trace
        (correctedDifferencePacket S M
            (fun qa : lowerPrimePowerLabels P R => qa.1)
            (canonicalCoherentVCoefficient P R epsilon f) *
         correctedDifferencePacket S M
            (fun qa : lowerPrimePowerLabels P R => qa.1)
            (canonicalCoherentVCoefficient P R epsilon f)) := by
  have hcoeff : coherentHouseholderCoefficient P R epsilon f =
      splitCoefficient P
        (vToRawHeckeCoefficient
          (fun qa : lowerPrimePowerLabels P R => qa.1)
          (canonicalCoherentVCoefficient P R epsilon f)) := by
    simpa only [canonicalCoherentVCoefficient] using
      coherentHouseholderCoefficient_eq_split_vToRaw P R epsilon f
  rw [hcoeff]
  apply clippedOrientationTrace_vToRaw
  · intro qa
    exact (mem_primePowerLabels_iff.mp
      (Finset.mem_filter.mp qa.property).1).2.2.1
  · intro qa
    exact (mem_primePowerLabels_iff.mp
      (Finset.mem_filter.mp qa.property).1).2.2.2.1
  · intro qa
    exact (mem_primePowerLabels_iff.mp
      (Finset.mem_filter.mp qa.property).1).2.2.2.2
  · exact hH

/-- The concrete A/B/C formula on the consumer's coefficient map. The
signed mixed trace involving the lower-prime-power correction is explicit. -/
theorem clippedOrientationTrace_coherentHouseholder_expanded
    {H P : ℕ} (S : InvolutedHeckeTower H P) (M : HeckeEichlerMetric S)
    (hH : 0 < H) (R epsilon : ℝ) (f : ℝ → ℝ) :
    let label : lowerPrimePowerLabels P R → ℕ × ℕ := fun qa => qa.1
    let c := canonicalCoherentVCoefficient P R epsilon f
    let A := ∑ qa, c qa • cuspPacketV M (label qa).1 (label qa).2
    let B := ∑ qa, (Real.tanh
      (horizonDistance P ((label qa).1 ^ (label qa).2) / 4) * c qa) •
        cuspPacketV M (label qa).1 (label qa).2
    let C := centeredPacket S M (lowerToothCorrection label c
      (fun n => Real.tanh (horizonDistance P n / 4)))
    clippedOrientationTrace S M
        (coherentHouseholderCoefficient P R epsilon f) =
      (1 / 2 : ℝ) * Matrix.trace (A * A) +
      (1 / 2 : ℝ) * Matrix.trace (B * B) +
      Matrix.trace (B * C) + (1 / 2 : ℝ) * Matrix.trace (C * C) := by
  dsimp only
  rw [clippedOrientationTrace_coherentHouseholder S M hH R epsilon f,
    correctedDifferencePacket_trace_square]
  ring

end
end RHClose.Verification.September26RadialWeld

#print axioms RHClose.Verification.September26RadialWeld.clippedOrientationTrace_coherentHouseholder
#print axioms RHClose.Verification.September26RadialWeld.clippedOrientationTrace_coherentHouseholder_expanded
