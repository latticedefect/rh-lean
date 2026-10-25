import RHClose.verification.September26RadialWeld.RadialOrientationWeld

/-!
The covariance match alone does not discharge the energy match. This file
isolates the additional forward/reflected cross trace and expands its exact
lower-prime-power correction. Reuse: Mathlib.LinearAlgebra.Matrix.Trace
(`trace_mul_comm`), CuspVOrientation, and the preceding radial weld.
The corpus search is recorded in energy-cross-search.txt.
-/

namespace RHClose.Verification.September26RadialWeld

open Matrix Filter
open RHClose.InvoluteQToP RHClose.HouseholderHorizonLift
open RHClose.CoherentHouseholderSplit RHClose.CuspVOrientation
open RHClose.OrientationPhotonClip RHClose.BrandtVPhotonSplit
open RHClose.GoldenHorizonRelativeKernel
open scoped BigOperators Topology

noncomputable section

/-- The actual coefficient map in ClippedGlobalClose is exactly the one
used in the preceding V-to-T identities. Both normalization factors occur
before the operator is squared; sqrt(2) must not be dropped. -/
theorem coherentHouseholderCoefficient_eq_split_vToRaw
    (P : ℕ) (R epsilon : ℝ) (f : ℝ → ℝ) :
    let label : lowerPrimePowerLabels P R → ℕ × ℕ := fun qa => qa.1
    let c := householderVCoefficient
      (lowerShellWeight P R epsilon)
      (fun qa : lowerPrimePowerLabels P R => vMass qa.1)
      (shellEvaluation P label f)
    coherentHouseholderCoefficient P R epsilon f =
      splitCoefficient P (vToRawHeckeCoefficient label
        ((brandtTraceAmplitude P * Real.sqrt 2) • c)) := by
  dsimp only
  change splitCoefficient P
    ((brandtTraceAmplitude P * Real.sqrt 2) •
      (vToRawHeckeCoefficient (fun qa : lowerPrimePowerLabels P R => qa.1)
        (householderVCoefficient (lowerShellWeight P R epsilon)
          (fun qa : lowerPrimePowerLabels P R => vMass qa.1)
          (shellEvaluation P (fun qa : lowerPrimePowerLabels P R => qa.1) f)))) = _
  simp only [map_smul]

variable {H p : ℕ} (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)

def clippedCrossTrace (d : ℕ → ℝ) : ℝ :=
  Matrix.trace (clippedForwardOperator S M d * clippedReflectedOperator S M d)

/-- The signed cross term, not the nonnegative individual orientation
squares, measures the gap between coherent covariance and energy. -/
theorem clippedOrientationTrace_eq_coherent_sub_cross (d : ℕ → ℝ) :
    clippedOrientationTrace S M d =
      clippedCoherentTrace S M d - 2 * clippedCrossTrace S M d := by
  unfold clippedOrientationTrace clippedCoherentTrace clippedCrossTrace
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  rw [Matrix.trace_mul_comm (clippedReflectedOperator S M d)
    (clippedForwardOperator S M d)]
  ring

theorem clippedCrossTrace_eq_half_coherent_sub_orientation (d : ℕ → ℝ) :
    clippedCrossTrace S M d =
      (clippedCoherentTrace S M d - clippedOrientationTrace S M d) / 2 := by
  rw [clippedOrientationTrace_eq_coherent_sub_cross]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact expansion of D = B + C, where B is the filtered cusp packet and
C is the lower-tooth correction. In particular 2 tr(B C) is retained. -/
theorem correctedDifferencePacket_trace_square
    (label : ι → ℕ × ℕ) (c : ι → ℝ) :
    let B := ∑ i, (Real.tanh
      (horizonDistance p ((label i).1 ^ (label i).2) / 4) * c i) •
        cuspPacketV M (label i).1 (label i).2
    let C := centeredPacket S M (lowerToothCorrection label c
      (fun n => Real.tanh (horizonDistance p n / 4)))
    Matrix.trace (correctedDifferencePacket S M label c *
      correctedDifferencePacket S M label c) =
      Matrix.trace (B * B) + 2 * Matrix.trace (B * C) + Matrix.trace (C * C) := by
  dsimp only
  unfold correctedDifferencePacket
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  rw [Matrix.trace_mul_comm
    (centeredPacket S M (lowerToothCorrection label c
      (fun n => Real.tanh (horizonDistance p n / 4))))
    (∑ i, (Real.tanh
      (horizonDistance p ((label i).1 ^ (label i).2) / 4) * c i) •
        cuspPacketV M (label i).1 (label i).2)]
  ring

/-- The exact signed horizon cross trace after the V-to-T correction.
Covariance fixes tr(A²); energy also needs tr(B²)+2tr(B C)+tr(C²). -/
theorem clippedCrossTrace_vToRaw
    (label : ι → ℕ × ℕ) (c : ι → ℝ)
    (hprime : ∀ i, (label i).1.Prime)
    (hpos : ∀ i, 1 ≤ (label i).2)
    (hlevel : ∀ i, (label i).1 ^ (label i).2 < p)
    (hH : 0 < H) :
    let A := ∑ i, c i • cuspPacketV M (label i).1 (label i).2
    let B := ∑ i, (Real.tanh
      (horizonDistance p ((label i).1 ^ (label i).2) / 4) * c i) •
        cuspPacketV M (label i).1 (label i).2
    let C := centeredPacket S M (lowerToothCorrection label c
      (fun n => Real.tanh (horizonDistance p n / 4)))
    clippedCrossTrace S M (splitCoefficient p (vToRawHeckeCoefficient label c)) =
      (Matrix.trace (A * A) - Matrix.trace (B * B) -
        2 * Matrix.trace (B * C) - Matrix.trace (C * C)) / 4 := by
  dsimp only
  rw [clippedCrossTrace_eq_half_coherent_sub_orientation,
    clippedCoherentTrace_vToRaw_eq_cusp_square S M label c hprime hpos hlevel hH,
    clippedOrientationTrace_vToRaw S M label c hprime hpos hlevel hH,
    correctedDifferencePacket_trace_square]
  ring

/-- Even after coherent covariance convergence has been proved on a chosen
coefficient map, the energy limit is equivalent to this separate signed cross
limit. This theorem does not assume or construct either supplier. For the RH
consumer C = Var/4, the required cross limit is Var/8 - E/2. -/
theorem orientation_tendsto_iff_cross_of_coherent
    {Hk pk : ℕ → ℕ} (Sk : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (Mk : ∀ k, HeckeEichlerMetric (Sk k)) (d : ℕ → ℕ → ℝ)
    (C E : ℝ)
    (hcoh : Tendsto (fun k => clippedCoherentTrace (Sk k) (Mk k) (d k))
      atTop (nhds C)) :
    Tendsto (fun k => clippedOrientationTrace (Sk k) (Mk k) (d k))
      atTop (nhds E) ↔
    Tendsto (fun k => clippedCrossTrace (Sk k) (Mk k) (d k))
      atTop (nhds ((C - E) / 2)) := by
  constructor
  · intro henergy
    simpa only [clippedCrossTrace_eq_half_coherent_sub_orientation] using
      (hcoh.sub henergy).div_const 2
  · intro hcross
    have h := hcoh.sub (hcross.const_mul 2)
    have htarget : C - 2 * ((C - E) / 2) = E := by ring
    simpa only [← clippedOrientationTrace_eq_coherent_sub_cross, htarget] using h

end
end RHClose.Verification.September26RadialWeld

#print axioms RHClose.Verification.September26RadialWeld.clippedOrientationTrace_eq_coherent_sub_cross
#print axioms RHClose.Verification.September26RadialWeld.coherentHouseholderCoefficient_eq_split_vToRaw
#print axioms RHClose.Verification.September26RadialWeld.correctedDifferencePacket_trace_square
#print axioms RHClose.Verification.September26RadialWeld.clippedCrossTrace_vToRaw
#print axioms RHClose.Verification.September26RadialWeld.orientation_tendsto_iff_cross_of_coherent
