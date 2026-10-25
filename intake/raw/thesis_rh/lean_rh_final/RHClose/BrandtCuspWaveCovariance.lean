import RHClose.BrandtCuspColumnProfile

/-!
# Full photon-free V-wave as Brandt class covariance

The single-tooth column profile extends to an arbitrary finite coherent
prime-power packet using the *same* coefficients in every matrix entry.
The full wave is assembled before squaring, so all cross-tooth terms remain.
This is covariance on Brandt classes, not yet the moving horizon-shell
covariance or the Pólya variance limit.
-/

namespace RHClose.BrandtCuspWaveCovariance

open Matrix RHClose.InvoluteQToP RHClose.BrandtVPhotonSplit
open RHClose.BrandtCuspColumnProfile RHClose.BrandtVPacketSynthesis
open RHClose.BrandtVPhoton
open scoped BigOperators

noncomputable section

variable {H p : ℕ} (S : InvolutedHeckeTower H p)
  (M : HeckeEichlerMetric S)

/-- The complete cusp matrix on a finite prime-power support. -/
def cuspPacketWave (support : Finset (ℕ × ℕ))
    (coefficient : (ℕ × ℕ) → ℝ) : Matrix (Fin H) (Fin H) ℝ :=
  ∑ qa ∈ support, coefficient qa • cuspPacketV M qa.1 qa.2

theorem cuspPacketWave_photon_zero (hH : 0 < H)
    (support : Finset (ℕ × ℕ)) (coefficient : (ℕ × ℕ) → ℝ)
    (hprime : ∀ qa ∈ support, qa.1.Prime)
    (hpos : ∀ qa ∈ support, 1 ≤ qa.2)
    (hlevel : ∀ qa ∈ support, qa.1 ^ qa.2 < p) :
    cuspPacketWave S M support coefficient *ᵥ unitPacketPhoton M = 0 := by
  unfold cuspPacketWave
  rw [Matrix.sum_mulVec]
  apply Finset.sum_eq_zero
  intro qa hqa
  rw [Matrix.smul_mulVec,
    cuspPacketV_photon_zero S M hH (hprime qa hqa)
      (hpos qa hqa) (hlevel qa hqa)]
  simp

theorem cuspPacketWave_transpose (support : Finset (ℕ × ℕ))
    (coefficient : (ℕ × ℕ) → ℝ) :
    (cuspPacketWave S M support coefficient)ᵀ =
      cuspPacketWave S M support coefficient := by
  unfold cuspPacketWave
  simp_rw [Matrix.transpose_sum, Matrix.transpose_smul,
    cuspPacketV_transpose M]

/-- The complete trace square is the double prime-power Gram, including
all off-diagonal `qa ≠ rb` interference terms. -/
theorem cuspPacketWave_trace_eq_pairSum
    (support : Finset (ℕ × ℕ))
    (coefficient : (ℕ × ℕ) → ℝ) :
    Matrix.trace (cuspPacketWave S M support coefficient *
        cuspPacketWave S M support coefficient) =
      ∑ qa ∈ support, ∑ rb ∈ support,
        coefficient qa * coefficient rb *
          Matrix.trace (cuspPacketV M qa.1 qa.2 *
            cuspPacketV M rb.1 rb.2) := by
  unfold cuspPacketWave
  rw [Finset.sum_mul_sum]
  simp only [Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro qa _
  apply Finset.sum_congr rfl
  intro rb _
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul]
  simp only [smul_eq_mul]
  ring

/-- The class-profile covariance of the full wave equals its entire trace
square; no cross-prime or cross-prime-power term has been dropped. -/
theorem cuspPacketWave_covariance_eq_trace (hH : 0 < H)
    (support : Finset (ℕ × ℕ)) (coefficient : (ℕ × ℕ) → ℝ)
    (hprime : ∀ qa ∈ support, qa.1.Prime)
    (hpos : ∀ qa ∈ support, 1 ≤ qa.2)
    (hlevel : ∀ qa ∈ support, qa.1 ^ qa.2 < p) :
    (∑ j, (columnProfile (cuspPacketWave S M support coefficient)
          (unitPacketPhoton M) j) ⬝ᵥ
        RHClose.ProfileEdgeVariance.covarianceNumerator
          (fun i => unitPacketPhoton M i ^ 2) *ᵥ
          (columnProfile (cuspPacketWave S M support coefficient)
            (unitPacketPhoton M) j)) =
      (unitPacketPhoton M ⬝ᵥ unitPacketPhoton M) *
        Matrix.trace (cuspPacketWave S M support coefficient *
          cuspPacketWave S M support coefficient) := by
  exact sum_columnProfile_covariance_eq_mass_mul_trace _ _
    (unitPacketPhoton_coord_ne_zero M hH)
    (cuspPacketWave_photon_zero S M hH support coefficient hprime hpos hlevel)
    (cuspPacketWave_transpose S M support coefficient)

/-- The single all-tooth coefficient map appears on both sides: a centered
Brandt class covariance and the complete, cross-tooth cusp trace Gram. -/
theorem cuspPacketWave_covariance_eq_pairSum (hH : 0 < H)
    (support : Finset (ℕ × ℕ)) (coefficient : (ℕ × ℕ) → ℝ)
    (hprime : ∀ qa ∈ support, qa.1.Prime)
    (hpos : ∀ qa ∈ support, 1 ≤ qa.2)
    (hlevel : ∀ qa ∈ support, qa.1 ^ qa.2 < p) :
    (∑ j, (columnProfile (cuspPacketWave S M support coefficient)
          (unitPacketPhoton M) j) ⬝ᵥ
        RHClose.ProfileEdgeVariance.covarianceNumerator
          (fun i => unitPacketPhoton M i ^ 2) *ᵥ
          (columnProfile (cuspPacketWave S M support coefficient)
            (unitPacketPhoton M) j)) =
      (unitPacketPhoton M ⬝ᵥ unitPacketPhoton M) *
        (∑ qa ∈ support, ∑ rb ∈ support,
          coefficient qa * coefficient rb *
            Matrix.trace (cuspPacketV M qa.1 qa.2 *
              cuspPacketV M rb.1 rb.2)) := by
  rw [cuspPacketWave_covariance_eq_trace S M hH support coefficient
    hprime hpos hlevel, cuspPacketWave_trace_eq_pairSum]

end

end RHClose.BrandtCuspWaveCovariance

#print axioms RHClose.BrandtCuspWaveCovariance.cuspPacketWave_photon_zero
#print axioms RHClose.BrandtCuspWaveCovariance.cuspPacketWave_transpose
#print axioms RHClose.BrandtCuspWaveCovariance.cuspPacketWave_trace_eq_pairSum
#print axioms RHClose.BrandtCuspWaveCovariance.cuspPacketWave_covariance_eq_trace
#print axioms RHClose.BrandtCuspWaveCovariance.cuspPacketWave_covariance_eq_pairSum
