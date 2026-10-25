import RHClose.CoherentHouseholderSplit

/-!
# The V cusp packet in the clipped orientation coordinates

The twisted prime-energy branch uses `cuspPacketV`; the clipped-wave branch
uses `centeredPacket` after V-to-T coefficient conversion. These are the same
finite operator when assembled with the same scalar V coefficients. The
conversion includes the lower-power subtraction and the identity tooth.

This connects the existing V-to-T assembly in `HouseholderHorizonLift`, the
canonical metric conjugacy in `JacquetLanglandsAdelicLift`, and the photon
split in `BrandtVPhotonSplit`. It then feeds `CoherentHouseholderSplit`'s
actual inverse-amplitude orientation map. No energy/variance limit is added.
The difference operator is filtered on raw T indices. Its failure to commute
with V-to-T conversion is given by `lowerToothCorrection`, including T₁ at
exponent two; `clipped_difference_vToRaw` keeps this term in the operator.

Searches for V-to-T/cusp/centered-packet assembly covered RHClose (including
verification), SpherePacking, ClassicalRH, RiemannHypothesis and
PrimeNumberTheoremAnd. The source reductions used below already exist;
these theorems connect their normalized, photon-clipped outputs.
-/

namespace RHClose.CuspVOrientation

open Matrix RHClose.InvoluteQToP RHClose.BrandtVEdgeTrace
open RHClose.HouseholderHorizonLift RHClose.BrandtVPacketSynthesis
open RHClose.JacquetLanglandsAdelicLift RHClose.PhotonWardCentering
open RHClose.BrandtVPhoton RHClose.BrandtVPhotonSplit
open RHClose.BrandtAllPrimePowerV RHClose.CompleteWaveTraceStitch
open RHClose.OrientationPhotonClip RHClose.CoherentHouseholderSplit
open RHClose.GoldenHorizonRelativeKernel
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Correction when a raw-index multiplier crosses the V-to-T subtraction.
It is supported on the lower terms of V labels of exponent at least two. -/
def lowerToothCorrection (label : ι → ℕ × ℕ) (c : ι → ℝ)
    (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i, if 2 ≤ (label i).2 ∧ n = (label i).1 ^ ((label i).2 - 2) then
    (r ((label i).1 ^ (label i).2) -
      r ((label i).1 ^ ((label i).2 - 2))) * c i else 0

/-- Exact multiplier conversion, before any trace or norm is taken. -/
theorem filter_vToRaw (label : ι → ℕ × ℕ) (c : ι → ℝ) (r : ℕ → ℝ) :
    (fun n => r n * vToRawHeckeCoefficient label c n) =
      vToRawHeckeCoefficient label
        (fun i => r ((label i).1 ^ (label i).2) * c i) +
      lowerToothCorrection label c r := by
  funext n
  change r n * (∑ i, rawToothBasis (label i) n * c i) =
    (∑ i, rawToothBasis (label i) n *
      (r ((label i).1 ^ (label i).2) * c i)) + _
  unfold lowerToothCorrection
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  unfold rawToothBasis
  by_cases hm : n = (label i).1 ^ (label i).2
  · by_cases hl : 2 ≤ (label i).2 ∧ n = (label i).1 ^ ((label i).2 - 2)
    · simp only [if_pos hm, if_pos hl]
      rw [← hm, ← hl.2]
      ring
    · simp only [if_pos hm, if_neg hl]
      rw [← hm]
      ring
  · by_cases hl : 2 ≤ (label i).2 ∧ n = (label i).1 ^ ((label i).2 - 2)
    · simp only [if_neg hm, if_pos hl]
      rw [← hl.2]
      ring
    · simp only [if_neg hm, if_neg hl]
      ring

/-- The actual quarter-rapidity filter, with the lower-power correction. -/
theorem differenceCoefficient_vToRaw (P : ℕ)
    (label : ι → ℕ × ℕ) (c : ι → ℝ) :
    differenceCoefficient P (vToRawHeckeCoefficient label c) =
      vToRawHeckeCoefficient label
        (fun i => Real.tanh
          (horizonDistance P ((label i).1 ^ (label i).2) / 4) * c i) +
      lowerToothCorrection label c
        (fun n => Real.tanh (horizonDistance P n / 4)) :=
  filter_vToRaw label c _

variable [DecidableEq ι]
variable {H p : ℕ} (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
variable (label : ι → ℕ × ℕ) (c : ι → ℝ)
variable (hprime : ∀ i, (label i).1.Prime)
variable (hpos : ∀ i, 1 ≤ (label i).2)
variable (hlevel : ∀ i, (label i).1 ^ (label i).2 < p)

include S hprime hpos hlevel

/-- V-to-T assembly commutes with the actual Eichler normalization. -/
theorem normalized_vToRaw_eq_packet :
    normalizedCompleteOperator S M (Finset.Ico 1 p)
      (vToRawHeckeCoefficient label c) =
      ∑ i, c i • packetV S M (label i).1 (label i).2 := by
  unfold normalizedCompleteOperator
  rw [NormalizedHeckeLift.completeAdelic_eq_conj,
    completeHeckeOperator_vToRaw_eq_vWave S label c hprime hpos hlevel]
  change eichlerNormalization M *
      (∑ i, c i • vHeckeMatrix S (label i).1 (label i).2) *
        eichlerDenormalization M = _
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, packetV_eq_conj]

/-- The Ward scalar is the same sum of V photon eigenvalues in either
coordinate system. Nonempty carrier is used to read the eigenvalue. -/
theorem ward_vToRaw_eq_mass (hH : 0 < H) :
    waveWardMoment p (Finset.Ico 1 p) (vToRawHeckeCoefficient label c) =
      ∑ i, c i * vMassNorm (label i) := by
  have h := completeHeckeOperator_photon_eigen S (Finset.Ico 1 p)
    (vToRawHeckeCoefficient label c) (by
      intro n hn
      have hn' := Finset.mem_Ico.mp hn
      exact ⟨by omega, hn'.2.le⟩)
  rw [completeHeckeOperator_vToRaw_eq_vWave S label c hprime hpos hlevel] at h
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec] at h
  simp_rw [vHeckeMatrix_photon_eigen S (hprime _) (hpos _) (hlevel _),
    smul_smul] at h
  have hi := congrArg (fun v : Fin H → ℝ => v ⟨0, hH⟩) h
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one] using hi.symm

/-- Photon projection after complete V-to-T assembly equals assembly of
the actual cusp V matrices. All cross-tooth terms remain inside the operator. -/
theorem centered_vToRaw_eq_cusp (hH : 0 < H) :
    centeredPacket S M (vToRawHeckeCoefficient label c) =
      ∑ i, c i • cuspPacketV M (label i).1 (label i).2 := by
  unfold centeredPacket
  rw [normalized_vToRaw_eq_packet S M label c hprime hpos hlevel,
    ward_vToRaw_eq_mass S label c hprime hpos hlevel hH]
  simp only [cuspPacketV, smul_sub, smul_smul, Finset.sum_sub_distrib,
    Finset.sum_smul]

/-- The existing coherent-preserving orientation split realizes that same
cusp V packet, using the explicit converted coefficients. -/
theorem clipped_coherent_vToRaw_eq_cusp (hH : 0 < H) :
    clippedForwardOperator S M
        (splitCoefficient p (vToRawHeckeCoefficient label c)) +
      clippedReflectedOperator S M
        (splitCoefficient p (vToRawHeckeCoefficient label c)) =
      ∑ i, c i • cuspPacketV M (label i).1 (label i).2 := by
  rw [clipped_coherent_split,
    centered_vToRaw_eq_cusp S M label c hprime hpos hlevel hH]

/-- Equality persists after the full wave is squared, not just toothwise. -/
theorem clippedCoherentTrace_vToRaw_eq_cusp_square (hH : 0 < H) :
    clippedCoherentTrace S M
        (splitCoefficient p (vToRawHeckeCoefficient label c)) =
      Matrix.trace
        ((∑ i, c i • cuspPacketV M (label i).1 (label i).2) *
         (∑ i, c i • cuspPacketV M (label i).1 (label i).2)) := by
  rw [clippedCoherentTrace_split,
    centered_vToRaw_eq_cusp S M label c hprime hpos hlevel hH]

/-- The orientation difference is the filtered cusp V packet plus the
explicit lower-prime-power correction, projected in the same metric. -/
theorem clipped_difference_vToRaw (hH : 0 < H) :
    clippedForwardOperator S M
        (splitCoefficient p (vToRawHeckeCoefficient label c)) -
      clippedReflectedOperator S M
        (splitCoefficient p (vToRawHeckeCoefficient label c)) =
      (∑ i, (Real.tanh
        (horizonDistance p ((label i).1 ^ (label i).2) / 4) * c i) •
          cuspPacketV M (label i).1 (label i).2) +
      centeredPacket S M (lowerToothCorrection label c
        (fun n => Real.tanh (horizonDistance p n / 4))) := by
  rw [clipped_difference_split, differenceCoefficient_vToRaw, centeredPacket_add,
    centered_vToRaw_eq_cusp S M label _ hprime hpos hlevel hH]

end

end RHClose.CuspVOrientation

#print axioms RHClose.CuspVOrientation.lowerToothCorrection
#print axioms RHClose.CuspVOrientation.filter_vToRaw
#print axioms RHClose.CuspVOrientation.differenceCoefficient_vToRaw
#print axioms RHClose.CuspVOrientation.normalized_vToRaw_eq_packet
#print axioms RHClose.CuspVOrientation.ward_vToRaw_eq_mass
#print axioms RHClose.CuspVOrientation.centered_vToRaw_eq_cusp
#print axioms RHClose.CuspVOrientation.clipped_coherent_vToRaw_eq_cusp
#print axioms RHClose.CuspVOrientation.clippedCoherentTrace_vToRaw_eq_cusp_square
#print axioms RHClose.CuspVOrientation.clipped_difference_vToRaw
