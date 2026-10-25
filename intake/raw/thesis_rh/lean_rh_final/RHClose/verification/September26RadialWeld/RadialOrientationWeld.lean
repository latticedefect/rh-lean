import RHClose.Zeta5WeilTransfer
import RHClose.CuspVOrientation

/-!
The finite radial sum, the complete cusp Gram, and the corrected clipped
orientation square in one identity. The displayed remainder is calculated,
not assumed to vanish. This file does not assert residual positivity or RH.

Reused analytic reduction: SpherePacking.ForMathlib.IntegrablePowMulExp,
through Zeta5LevyKernel.candidateKernel_eq_weight_tail. The finite operator
reduction is CuspVOrientation.clipped_difference_vToRaw, including its lower
tooth correction. Corpus searches are preserved beside this file.
-/

namespace RHClose.Verification.September26RadialWeld

open Matrix
open RHClose.InvoluteQToP RHClose.HouseholderHorizonLift
open RHClose.CoherentHouseholderSplit RHClose.CuspVOrientation
open RHClose.OrientationPhotonClip RHClose.BrandtVPhotonSplit
open RHClose.GoldenHorizonRelativeKernel
open RHClose.GoldenHorizonCovarianceQuadrature
open RHClose.TwistedHorizonResidual RHClose.TwistedCuspSynthesis
open RHClose.PrimePowerLabelSupport RHClose.OctantEnergyProfile
open RHClose.OctantVarianceProfile RHClose.Zeta5WeilTransfer
open RHClose.WeightedJumpIdentity RiemannHypothesis.PolyaKernel
open scoped BigOperators

noncomputable section

/-- The actual finite radial energy already has the same exact ζ(5) tail
weight as its continuum limit. This is a finite identity, without PNT. -/
theorem compactLowerHorizonPackingEnergy_eq_zeta5
    (R : ℝ) (P : ℕ) (chi f : ℝ → ℝ) :
    compactLowerHorizonPackingEnergy R P chi f =
      ∑ n ∈ (Finset.Ioc ⌊Real.exp (Real.log (P : ℝ) - R)⌋₊
          ⌊Real.exp (Real.log (P : ℝ) + R)⌋₊).filter (fun n => n < P),
        chi (horizonDistance P n) *
          ((ArithmeticFunction.vonMangoldt n / (n : ℝ)) *
            (Real.exp (3 * horizonDistance P n / 2) *
              weightTail (horizonDistance P n)) *
            weightedJump Phi f (horizonDistance P n)) := by
  unfold compactLowerHorizonPackingEnergy
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_filter.mp hn
  have hn0 : 0 < n := by
    have := (Finset.mem_Ioc.mp hn'.1).1
    omega
  unfold horizonRelativeRadialTerm horizonRelativeWeight
  rw [RHClose.Zeta5LevyKernel.candidateKernel_eq_weight_tail
    (horizonDistance_pos hn0 hn'.2)]
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H p : ℕ} (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)

/-- Literal corrected difference packet. The correction remains inside the
square, so the cross terms involving lower prime powers are retained. -/
def correctedDifferencePacket (label : ι → ℕ × ℕ) (c : ι → ℝ) :
    Matrix (Fin H) (Fin H) ℝ :=
  (∑ i, (Real.tanh
      (horizonDistance p ((label i).1 ^ (label i).2) / 4) * c i) •
        cuspPacketV M (label i).1 (label i).2) +
    centeredPacket S M (lowerToothCorrection label c
      (fun n => Real.tanh (horizonDistance p n / 4)))

/-- The exact orientation trace after converting the complete V packet.
The first square is the completed coherent cusp Gram. -/
theorem clippedOrientationTrace_vToRaw
    (label : ι → ℕ × ℕ) (c : ι → ℝ)
    (hprime : ∀ i, (label i).1.Prime)
    (hpos : ∀ i, 1 ≤ (label i).2)
    (hlevel : ∀ i, (label i).1 ^ (label i).2 < p)
    (hH : 0 < H) :
    clippedOrientationTrace S M
        (splitCoefficient p (vToRawHeckeCoefficient label c)) =
      (1 / 2 : ℝ) * Matrix.trace
        ((∑ i, c i • cuspPacketV M (label i).1 (label i).2) *
         (∑ i, c i • cuspPacketV M (label i).1 (label i).2)) +
      (1 / 2 : ℝ) * Matrix.trace
        (correctedDifferencePacket S M label c *
         correctedDifferencePacket S M label c) := by
  have h := clipped_orientation_defect_eq_half_difference S M
    (splitCoefficient p (vToRawHeckeCoefficient label c))
  rw [clippedCoherentTrace_vToRaw_eq_cusp_square S M label c
    hprime hpos hlevel hH,
    clipped_difference_vToRaw S M label c hprime hpos hlevel hH] at h
  change _ - _ = (1 / 2 : ℝ) * Matrix.trace
    (correctedDifferencePacket S M label c *
     correctedDifferencePacket S M label c) at h
  linarith

/-- Direct attempt to identify the actual radial residual with the known
nonnegative orientation square: the remainder is exactly the energy mismatch
minus the covariance mismatch, with the coefficients 1/2 and 1/8 unchanged.
No equality or sign for either mismatch is introduced as a hypothesis. -/
theorem finiteResidual_sub_correctedSquare
    (label : ι → ℕ × ℕ) (c : ι → ℝ)
    (hprime : ∀ i, (label i).1.Prime)
    (hpos : ∀ i, 1 ≤ (label i).2)
    (hlevel : ∀ i, (label i).1 ^ (label i).2 < p)
    (hH : 0 < H)
    (R : ℝ) (f : ℝ → ℝ) (hfc : Continuous f)
    (hfs : HasCompactSupport f) (gamma : ℝ) :
    finiteResidual S M R f hfc hfs gamma -
        (1 / 2 : ℝ) * Matrix.trace
          (correctedDifferencePacket S M label c *
           correctedDifferencePacket S M label c) =
      (twistedCuspEnergy M (primePowerLabels p) f hfc hfs gamma +
        compactLowerHorizonPackingEnergy R p (levyTaper (1 / R) R) f -
        clippedOrientationTrace S M
          (splitCoefficient p (vToRawHeckeCoefficient label c))) -
      ((1 / 8 : ℝ) * compactHorizonPairCovariance R p (polyaProfile R) f -
        (1 / 2 : ℝ) * Matrix.trace
          ((∑ i, c i • cuspPacketV M (label i).1 (label i).2) *
           (∑ i, c i • cuspPacketV M (label i).1 (label i).2))) := by
  rw [finiteResidual_eq_synthesis,
    clippedOrientationTrace_vToRaw S M label c hprime hpos hlevel hH]
  ring

end
end RHClose.Verification.September26RadialWeld

#print axioms RHClose.Verification.September26RadialWeld.compactLowerHorizonPackingEnergy_eq_zeta5
#print axioms RHClose.Verification.September26RadialWeld.clippedOrientationTrace_vToRaw
#print axioms RHClose.Verification.September26RadialWeld.finiteResidual_sub_correctedSquare
