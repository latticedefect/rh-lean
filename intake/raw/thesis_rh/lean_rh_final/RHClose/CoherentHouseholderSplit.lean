import RHClose.OrientationPhotonClip
import RHClose.HouseholderHorizonLift

/-!+# Preserve the coherent V packet when splitting horizon orientations

The previous Householder candidate was multiplied by the horizon amplitude
sum before the coherent trace was taken. This changes its covariance norm.
The inverse-amplitude construction and quarter-rapidity identity already occur
locally inside `OctantTowerNull.exists_null_direction`. This adapter exposes
that existing construction as a fixed linear map and connects it to the
explicit Householder V packet and separate photon clipping. It divides each
raw Hecke coefficient by the positive amplitude sum first. The coherent
operator is then exactly the intended full V packet,
including all lower-order prime-power subtractions. Its difference operator
is the same raw packet filtered by `tanh(log(P/n)/4)`.

These are finite identities. No Brandt class remainder or Pólya energy limit
is assumed to vanish or claimed to be proved.
-/

namespace RHClose.CoherentHouseholderSplit

open Matrix RHClose.InvoluteQToP RHClose.GoldenHorizonRelativeKernel
open RHClose.GoldenHorizonMirrorBoost RHClose.CompleteWaveTraceStitch
open RHClose.OrientationPhotonClip RHClose.PhotonWardCentering
open RHClose.JacquetLanglandsAdelicLift RHClose.BrandtVPhotonSplit
open RHClose.HouseholderHorizonLift
open scoped BigOperators

noncomputable section

def amplitudeSum (u : ℝ) : ℝ :=
  forwardHorizonAmplitude u + reflectedHorizonAmplitude u

theorem amplitudeSum_pos (u : ℝ) : 0 < amplitudeSum u := by
  unfold amplitudeSum forwardHorizonAmplitude reflectedHorizonAmplitude
  have hden : 0 < Real.sqrt (2 * Real.cosh (u / 2)) :=
    Real.sqrt_pos.2 (mul_pos (by norm_num) (Real.cosh_pos _))
  exact add_pos (div_pos (Real.exp_pos _) hden)
    (div_pos (Real.exp_pos _) hden)

/-- A fixed linear inverse-amplitude map, applied after the complete V-to-T
coefficient conversion and before forming either horizon orientation. -/
def splitCoefficient (P : ℕ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun d n := d n / amplitudeSum (horizonDistance P n)
  map_add' d e := by ext n; simp [add_div]
  map_smul' a d := by ext n; simp [mul_div_assoc]

theorem coherentCoefficient_split (P : ℕ) (d : ℕ → ℝ) :
    coherentHorizonCoefficient P (splitCoefficient P d) = d := by
  funext n
  change forwardHorizonAmplitude (horizonDistance P n) *
        (d n / amplitudeSum (horizonDistance P n)) +
      reflectedHorizonAmplitude (horizonDistance P n) *
        (d n / amplitudeSum (horizonDistance P n)) = d n
  rw [← add_mul]
  change amplitudeSum (horizonDistance P n) *
    (d n / amplitudeSum (horizonDistance P n)) = d n
  field_simp [(amplitudeSum_pos _).ne']

theorem amplitudeDifference_div_sum (u : ℝ) :
    (forwardHorizonAmplitude u - reflectedHorizonAmplitude u) /
        amplitudeSum u = Real.tanh (u / 4) := by
  unfold amplitudeSum forwardHorizonAmplitude reflectedHorizonAmplitude
  rw [Real.tanh_eq]
  have hden : Real.sqrt (2 * Real.cosh (u / 2)) ≠ 0 :=
    (Real.sqrt_pos.2 (mul_pos (by norm_num) (Real.cosh_pos _))).ne'
  simp only [neg_div]
  field_simp [hden]

def differenceCoefficient (P : ℕ) (d : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.tanh (horizonDistance P n / 4) * d n

theorem differenceCoefficient_split (P : ℕ) (d : ℕ → ℝ) :
    (fun n => forwardHorizonCoefficient P (splitCoefficient P d) n -
      reflectedHorizonCoefficient P (splitCoefficient P d) n) =
        differenceCoefficient P d := by
  funext n
  change forwardHorizonAmplitude (horizonDistance P n) *
        (d n / amplitudeSum (horizonDistance P n)) -
      reflectedHorizonAmplitude (horizonDistance P n) *
        (d n / amplitudeSum (horizonDistance P n)) = _
  rw [← sub_mul]
  calc
    _ = ((forwardHorizonAmplitude (horizonDistance P n) -
        reflectedHorizonAmplitude (horizonDistance P n)) /
        amplitudeSum (horizonDistance P n)) * d n := by ring
    _ = _ := by rw [amplitudeDifference_div_sum]; rfl

variable {H P : ℕ} (S : InvolutedHeckeTower H P) (M : HeckeEichlerMetric S)

def centeredPacket (d : ℕ → ℝ) : Matrix (Fin H) (Fin H) ℝ :=
  normalizedCompleteOperator S M (Finset.Ico 1 P) d -
    waveWardMoment P (Finset.Ico 1 P) d •
      photonProjector (unitPacketPhoton M)

theorem centeredPacket_add (d e : ℕ → ℝ) :
    centeredPacket S M (d + e) =
      centeredPacket S M d + centeredPacket S M e := by
  unfold centeredPacket normalizedCompleteOperator completeAdelicOperator waveWardMoment
  simp only [Pi.add_apply, add_smul, add_mul, Finset.sum_add_distrib]
  module

theorem centeredPacket_sub (d e : ℕ → ℝ) :
    centeredPacket S M (d - e) =
      centeredPacket S M d - centeredPacket S M e := by
  unfold centeredPacket normalizedCompleteOperator completeAdelicOperator waveWardMoment
  simp only [Pi.sub_apply, sub_smul, sub_mul, Finset.sum_sub_distrib]
  module

theorem clipped_coherent_split (d : ℕ → ℝ) :
    clippedForwardOperator S M (splitCoefficient P d) +
      clippedReflectedOperator S M (splitCoefficient P d) =
        centeredPacket S M d := by
  change centeredPacket S M (forwardHorizonCoefficient P (splitCoefficient P d)) +
      centeredPacket S M (reflectedHorizonCoefficient P (splitCoefficient P d)) = _
  rw [← centeredPacket_add]
  change centeredPacket S M
      (coherentHorizonCoefficient P (splitCoefficient P d)) = _
  rw [coherentCoefficient_split]

theorem clipped_difference_split (d : ℕ → ℝ) :
    clippedForwardOperator S M (splitCoefficient P d) -
      clippedReflectedOperator S M (splitCoefficient P d) =
        centeredPacket S M (differenceCoefficient P d) := by
  change centeredPacket S M (forwardHorizonCoefficient P (splitCoefficient P d)) -
      centeredPacket S M (reflectedHorizonCoefficient P (splitCoefficient P d)) = _
  rw [← centeredPacket_sub]
  change centeredPacket S M
      (fun n => forwardHorizonCoefficient P (splitCoefficient P d) n -
        reflectedHorizonCoefficient P (splitCoefficient P d) n) = _
  rw [differenceCoefficient_split]

theorem clippedCoherentTrace_split (d : ℕ → ℝ) :
    clippedCoherentTrace S M (splitCoefficient P d) =
      Matrix.trace (centeredPacket S M d * centeredPacket S M d) := by
  unfold clippedCoherentTrace
  rw [clipped_coherent_split]

/-- Exact full-wave assembly: covariance packet plus its quarter-rapidity
difference packet. Both terms keep every cross-prime and prime-power term. -/
theorem clippedOrientationTrace_split (d : ℕ → ℝ) :
    clippedOrientationTrace S M (splitCoefficient P d) =
      (1 / 2 : ℝ) * Matrix.trace (centeredPacket S M d * centeredPacket S M d) +
      (1 / 2 : ℝ) * Matrix.trace
        (centeredPacket S M (differenceCoefficient P d) *
          centeredPacket S M (differenceCoefficient P d)) := by
  have h := clipped_orientation_defect_eq_half_difference S M (splitCoefficient P d)
  rw [clippedCoherentTrace_split, clipped_difference_split] at h
  linarith

/-- The unsplit Householder packet needs its full covariance norm. Its
existing `1/sqrt(2)` factor is undone here; the Brandt trace normalization
is still applied before squaring. -/
def normalizedCoherentPacketCoefficient (P : ℕ) (R epsilon : ℝ) :
    (ℝ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
  (brandtTraceAmplitude P * Real.sqrt 2) •
    canonicalLowerWindowCoefficient P R epsilon

def coherentHouseholderCoefficient (P : ℕ) (R epsilon : ℝ) :
    (ℝ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
  (splitCoefficient P).comp (normalizedCoherentPacketCoefficient P R epsilon)

theorem coherentHouseholderCoefficient_preserves_packet
    (P : ℕ) (R epsilon : ℝ) (f : ℝ → ℝ) :
    coherentHorizonCoefficient P (coherentHouseholderCoefficient P R epsilon f) =
      normalizedCoherentPacketCoefficient P R epsilon f :=
  coherentCoefficient_split P _

end

end RHClose.CoherentHouseholderSplit

#print axioms RHClose.CoherentHouseholderSplit.amplitudeSum
#print axioms RHClose.CoherentHouseholderSplit.amplitudeSum_pos
#print axioms RHClose.CoherentHouseholderSplit.splitCoefficient
#print axioms RHClose.CoherentHouseholderSplit.coherentCoefficient_split
#print axioms RHClose.CoherentHouseholderSplit.amplitudeDifference_div_sum
#print axioms RHClose.CoherentHouseholderSplit.differenceCoefficient
#print axioms RHClose.CoherentHouseholderSplit.differenceCoefficient_split
#print axioms RHClose.CoherentHouseholderSplit.centeredPacket
#print axioms RHClose.CoherentHouseholderSplit.centeredPacket_add
#print axioms RHClose.CoherentHouseholderSplit.centeredPacket_sub
#print axioms RHClose.CoherentHouseholderSplit.clipped_coherent_split
#print axioms RHClose.CoherentHouseholderSplit.clipped_difference_split
#print axioms RHClose.CoherentHouseholderSplit.clippedCoherentTrace_split
#print axioms RHClose.CoherentHouseholderSplit.clippedOrientationTrace_split
#print axioms RHClose.CoherentHouseholderSplit.normalizedCoherentPacketCoefficient
#print axioms RHClose.CoherentHouseholderSplit.coherentHouseholderCoefficient
#print axioms RHClose.CoherentHouseholderSplit.coherentHouseholderCoefficient_preserves_packet
