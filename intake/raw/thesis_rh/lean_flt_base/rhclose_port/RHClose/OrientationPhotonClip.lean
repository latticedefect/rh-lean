import RHClose.PhotonWardCentering
import RHClose.BrandtVPhotonSplit

/-!
# Clip the two horizon-orientation photons separately

The complete forward and reflected Hecke operators have different Ward
eigenvalues.  Their Born squares therefore contain two photon squares,
not merely the square of the coherent Ward sum.  The canonical Eichler
projector removes each photon after its full prime-power wave is assembled.
This is a finite identity at every supplied tower level; the same-window
cofinal transfer to the Pólya energy remains a separate theorem.
-/

namespace RHClose.OrientationPhotonClip

open Matrix RHClose.InvoluteQToP RHClose.InvolutedBornWave
open RHClose.PhotonWardCentering RHClose.GoldenHorizonMirrorBoost
open RHClose.JacquetLanglandsAdelicLift RHClose.BrandtVPhoton
open RHClose.BrandtVPhotonSplit RHClose.GlobalPeterssonLift
open RHClose.CompleteWaveTraceStitch
open RHClose.BrandtVPacketSynthesis

noncomputable section

variable {H p : ℕ} (S : InvolutedHeckeTower H p)
  (M : HeckeEichlerMetric S)

def normalizedCompleteOperator (support : Finset ℕ)
    (coefficient : ℕ → ℝ) : Matrix (Fin H) (Fin H) ℝ :=
  completeAdelicOperator (canonicalNormalizedHeckeLift S M)
    support coefficient

/-- The entire normalized Hecke wave still has exactly its Ward eigenvalue
on the common photon line. -/
theorem normalizedCompleteOperator_photon_eigen
    (support : Finset ℕ) (coefficient : ℕ → ℝ)
    (hsupport : ∀ n ∈ support, 0 < n ∧ n ≤ p) :
    normalizedCompleteOperator S M support coefficient *ᵥ packetPhoton M =
      waveWardMoment p support coefficient • packetPhoton M := by
  let J := canonicalNormalizedHeckeLift S M
  have h := J.complete_wave_intertwines support coefficient
    (fun _ => (1 : ℝ))
  have hward := completeHeckeOperator_photon_eigen S support coefficient hsupport
  have hpack : J.lift *ᵥ (fun _ => (1 : ℝ)) = packetPhoton M := by
    rfl
  have hwave : completeHeckeWave S support coefficient
      (fun _ => (1 : ℝ)) =
      waveWardMoment p support coefficient • (fun _ => (1 : ℝ)) := by
    rw [← completeHeckeOperator_mulVec]
    exact hward
  rw [hpack, hwave, Matrix.mulVec_smul, hpack] at h
  simpa [normalizedCompleteOperator, J] using h

theorem normalizedCompleteOperator_unitPhoton_eigen
    (support : Finset ℕ) (coefficient : ℕ → ℝ)
    (hsupport : ∀ n ∈ support, 0 < n ∧ n ≤ p) :
    normalizedCompleteOperator S M support coefficient *ᵥ
        unitPacketPhoton M =
      waveWardMoment p support coefficient • unitPacketPhoton M := by
  unfold unitPacketPhoton
  rw [Matrix.mulVec_smul,
    normalizedCompleteOperator_photon_eigen S M support coefficient hsupport,
    smul_comm]

theorem normalizedCompleteOperator_transpose
    (support : Finset ℕ) (coefficient : ℕ → ℝ) :
    (normalizedCompleteOperator S M support coefficient)ᵀ =
      normalizedCompleteOperator S M support coefficient := by
  unfold normalizedCompleteOperator completeAdelicOperator
  simp_rw [Matrix.transpose_sum, Matrix.transpose_smul,
    canonicalNormalizedHeckeLift_adjoint S M]

/-- Removing the rank-one photon from a complete normalized wave subtracts
exactly the square of its Ward moment from the trace square. -/
theorem complete_trace_eq_ward_sq_add_clipped
    (hH : 0 < H) (support : Finset ℕ) (coefficient : ℕ → ℝ)
    (hsupport : ∀ n ∈ support, 0 < n ∧ n ≤ p) :
    Matrix.trace (normalizedCompleteOperator S M support coefficient *
        normalizedCompleteOperator S M support coefficient) =
      waveWardMoment p support coefficient ^ 2 +
        Matrix.trace
          ((normalizedCompleteOperator S M support coefficient -
            waveWardMoment p support coefficient •
              photonProjector (unitPacketPhoton M)) *
           (normalizedCompleteOperator S M support coefficient -
            waveWardMoment p support coefficient •
              photonProjector (unitPacketPhoton M))) := by
  simpa only [pow_two] using
    trace_mul_eq_photon_add_complement (unitPacketPhoton M)
      (unitPacketPhoton_dot_self M hH)
      (normalizedCompleteOperator S M support coefficient)
      (normalizedCompleteOperator S M support coefficient)
      (waveWardMoment p support coefficient)
      (waveWardMoment p support coefficient)
      (normalizedCompleteOperator_unitPhoton_eigen S M support coefficient hsupport)
      (normalizedCompleteOperator_unitPhoton_eigen S M support coefficient hsupport)

def forwardOperator (coefficient : ℕ → ℝ) : Matrix (Fin H) (Fin H) ℝ :=
  normalizedCompleteOperator S M (Finset.Ico 1 p)
    (forwardHorizonCoefficient p coefficient)

def reflectedOperator (coefficient : ℕ → ℝ) : Matrix (Fin H) (Fin H) ℝ :=
  normalizedCompleteOperator S M (Finset.Ico 1 p)
    (reflectedHorizonCoefficient p coefficient)

def forwardWard (coefficient : ℕ → ℝ) : ℝ :=
  waveWardMoment p (Finset.Ico 1 p)
    (forwardHorizonCoefficient p coefficient)

def reflectedWard (coefficient : ℕ → ℝ) : ℝ :=
  waveWardMoment p (Finset.Ico 1 p)
    (reflectedHorizonCoefficient p coefficient)

def clippedForwardOperator (coefficient : ℕ → ℝ) :
    Matrix (Fin H) (Fin H) ℝ :=
  forwardOperator S M coefficient -
    forwardWard (p := p) coefficient • photonProjector (unitPacketPhoton M)

def clippedReflectedOperator (coefficient : ℕ → ℝ) :
    Matrix (Fin H) (Fin H) ℝ :=
  reflectedOperator S M coefficient -
    reflectedWard (p := p) coefficient • photonProjector (unitPacketPhoton M)

theorem clippedForwardOperator_kills_photon (hH : 0 < H)
    (coefficient : ℕ → ℝ) :
    clippedForwardOperator S M coefficient *ᵥ unitPacketPhoton M = 0 := by
  have hsupport : ∀ n ∈ Finset.Ico 1 p, 0 < n ∧ n ≤ p := by
    intro n hn
    have h := Finset.mem_Ico.mp hn
    exact ⟨by omega, h.2.le⟩
  unfold clippedForwardOperator forwardOperator forwardWard
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec,
    normalizedCompleteOperator_unitPhoton_eigen S M _ _ hsupport,
    photonProjector_mulVec_unit _ (unitPacketPhoton_dot_self M hH)]
  simp

theorem clippedReflectedOperator_kills_photon (hH : 0 < H)
    (coefficient : ℕ → ℝ) :
    clippedReflectedOperator S M coefficient *ᵥ unitPacketPhoton M = 0 := by
  have hsupport : ∀ n ∈ Finset.Ico 1 p, 0 < n ∧ n ≤ p := by
    intro n hn
    have h := Finset.mem_Ico.mp hn
    exact ⟨by omega, h.2.le⟩
  unfold clippedReflectedOperator reflectedOperator reflectedWard
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec,
    normalizedCompleteOperator_unitPhoton_eigen S M _ _ hsupport,
    photonProjector_mulVec_unit _ (unitPacketPhoton_dot_self M hH)]
  simp

theorem clippedForwardOperator_transpose (coefficient : ℕ → ℝ) :
    (clippedForwardOperator S M coefficient)ᵀ =
      clippedForwardOperator S M coefficient := by
  simp [clippedForwardOperator, forwardOperator, Matrix.transpose_sub,
    Matrix.transpose_smul, normalizedCompleteOperator_transpose,
    photonProjector, Matrix.transpose_vecMulVec]

theorem clippedReflectedOperator_transpose (coefficient : ℕ → ℝ) :
    (clippedReflectedOperator S M coefficient)ᵀ =
      clippedReflectedOperator S M coefficient := by
  simp [clippedReflectedOperator, reflectedOperator, Matrix.transpose_sub,
    Matrix.transpose_smul, normalizedCompleteOperator_transpose,
    photonProjector, Matrix.transpose_vecMulVec]

/-- Both complete orientations are squared *after* their individual
photon components are removed. -/
def clippedOrientationTrace (coefficient : ℕ → ℝ) : ℝ :=
  Matrix.trace (clippedForwardOperator S M coefficient *
    clippedForwardOperator S M coefficient) +
  Matrix.trace (clippedReflectedOperator S M coefficient *
    clippedReflectedOperator S M coefficient)

def clippedCoherentTrace (coefficient : ℕ → ℝ) : ℝ :=
  let A := clippedForwardOperator S M coefficient +
    clippedReflectedOperator S M coefficient
  Matrix.trace (A * A)

/-- The exact finite gap is the Hilbert--Schmidt square of the difference
between the two separately photon-clipped orientations. -/
theorem clipped_orientation_defect_eq_half_difference
    (coefficient : ℕ → ℝ) :
    clippedOrientationTrace S M coefficient -
        (1 / 2 : ℝ) * clippedCoherentTrace S M coefficient =
      (1 / 2 : ℝ) *
        Matrix.trace
          ((clippedForwardOperator S M coefficient -
              clippedReflectedOperator S M coefficient) *
           (clippedForwardOperator S M coefficient -
              clippedReflectedOperator S M coefficient)) := by
  let F := clippedForwardOperator S M coefficient
  let R := clippedReflectedOperator S M coefficient
  change Matrix.trace (F * F) + Matrix.trace (R * R) -
      (1 / 2 : ℝ) * Matrix.trace ((F + R) * (F + R)) =
    (1 / 2 : ℝ) * Matrix.trace ((F - R) * (F - R))
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add,
    Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub]
  ring

/-- The orientation photon correction is exactly the sum of *two* Ward
squares.  Centering only their coherent sum does not remove this term. -/
theorem orientation_trace_eq_two_ward_sq_add_clipped
    (hH : 0 < H) (coefficient : ℕ → ℝ) :
    Matrix.trace (forwardOperator S M coefficient *
        forwardOperator S M coefficient) +
      Matrix.trace (reflectedOperator S M coefficient *
        reflectedOperator S M coefficient) =
      forwardWard (p := p) coefficient ^ 2 +
        reflectedWard (p := p) coefficient ^ 2 +
          clippedOrientationTrace S M coefficient := by
  have hsupport : ∀ n ∈ Finset.Ico 1 p, 0 < n ∧ n ≤ p := by
    intro n hn
    have h := Finset.mem_Ico.mp hn
    exact ⟨by omega, h.2.le⟩
  have hF := complete_trace_eq_ward_sq_add_clipped S M hH
    (Finset.Ico 1 p) (forwardHorizonCoefficient p coefficient) hsupport
  have hR := complete_trace_eq_ward_sq_add_clipped S M hH
    (Finset.Ico 1 p) (reflectedHorizonCoefficient p coefficient) hsupport
  dsimp only [forwardOperator, reflectedOperator, forwardWard,
    reflectedWard, clippedOrientationTrace, clippedForwardOperator,
    clippedReflectedOperator]
  rw [hF, hR]
  ring

/-- The photon-clipped complete wave still satisfies the genuine finite
parallelogram half.  This is the inequality that can consume a quarter-
variance coherent limit and a full Pólya-energy orientation limit. -/
theorem half_clippedCoherentTrace_le_orientation
    (coefficient : ℕ → ℝ) :
    (1 / 2 : ℝ) * clippedCoherentTrace S M coefficient ≤
      clippedOrientationTrace S M coefficient := by
  let F := clippedForwardOperator S M coefficient
  let R := clippedReflectedOperator S M coefficient
  have hF : Fᵀ = F := clippedForwardOperator_transpose S M coefficient
  have hR : Rᵀ = R := clippedReflectedOperator_transpose S M coefficient
  have hFR : (F + R)ᵀ = F + R := by simp [Matrix.transpose_add, hF, hR]
  change (1 / 2 : ℝ) * Matrix.trace ((F + R) * (F + R)) ≤
    Matrix.trace (F * F) + Matrix.trace (R * R)
  rw [trace_mul_eq_entryGram F F hF,
    trace_mul_eq_entryGram R R hR,
    trace_mul_eq_entryGram (F + R) (F + R) hFR,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ij _
  simp only [Matrix.add_apply]
  nlinarith [sq_nonneg (F ij.1 ij.2 - R ij.1 ij.2)]

end

end RHClose.OrientationPhotonClip

#print axioms RHClose.OrientationPhotonClip.normalizedCompleteOperator_photon_eigen
#print axioms RHClose.OrientationPhotonClip.normalizedCompleteOperator_unitPhoton_eigen
#print axioms RHClose.OrientationPhotonClip.complete_trace_eq_ward_sq_add_clipped
#print axioms RHClose.OrientationPhotonClip.clippedForwardOperator_kills_photon
#print axioms RHClose.OrientationPhotonClip.clippedReflectedOperator_kills_photon
#print axioms RHClose.OrientationPhotonClip.orientation_trace_eq_two_ward_sq_add_clipped
#print axioms RHClose.OrientationPhotonClip.clipped_orientation_defect_eq_half_difference
#print axioms RHClose.OrientationPhotonClip.half_clippedCoherentTrace_le_orientation
