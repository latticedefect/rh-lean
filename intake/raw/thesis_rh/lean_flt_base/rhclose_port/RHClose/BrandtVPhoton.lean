import RHClose.BrandtVPacketSynthesis

/-!
# Photon line of the V prime-power packet

The Ward eigenvalue of a V tooth is its Plancherel mass norm. This is the
algebraic input for separating the photon from the moving packet synthesis;
it does not by itself estimate the photon contribution or remove the horizon
orientation residual.
-/

namespace RHClose.BrandtVPhoton

open Matrix RHClose.InvoluteQToP RHClose.InvolutedBornWave RHClose.BrandtAllPrimePowerV
open RHClose.BrandtVEdgeTrace
open RHClose.JacquetLanglandsAdelicLift RHClose.BrandtVPacketSynthesis
open ArithmeticFunction

noncomputable section

/-- The prime-power Ward eigenvalue of `V_{q^a}` is precisely its mass norm. -/
theorem sigmaV_eq_vMassNorm {q a : ℕ} (hq : q.Prime) (ha : 1 ≤ a) :
    (if a = 1 then (sigma 1 q : ℝ)
      else (sigma 1 (q ^ a) : ℝ) - (sigma 1 (q ^ (a - 2)) : ℝ)) =
      vMassNorm (q, a) := by
  by_cases ha1 : a = 1
  · subst a
    rw [if_pos rfl]
    rw [← pow_one q, sigma_one_apply_prime_pow hq]
    norm_num [Finset.sum_range_succ, vMassNorm]
  · have ha2 : 2 ≤ a := by omega
    rw [if_neg ha1, sigma_one_apply_prime_pow hq,
      sigma_one_apply_prime_pow hq]
    have hae : a - 2 + 2 = a := by omega
    rw [← hae]
    simp only [Finset.sum_range_succ]
    push_cast
    simp [vMassNorm]
    ring

/-- The unnormalized V operator acts on the Ward line by its mass norm. -/
theorem vHeckeMatrix_photon_eigen {H p q a : ℕ}
    (S : InvolutedHeckeTower H p)
    (hq : q.Prime) (ha : 1 ≤ a) (hlevel : q ^ a < p) :
    vHeckeMatrix S q a *ᵥ (fun _ => (1 : ℝ)) =
      vMassNorm (q, a) • (fun _ => (1 : ℝ)) := by
  by_cases ha1 : a = 1
  · subst a
    have hlevelq : q < p := by simpa using hlevel
    have hσ : (sigma 1 q : ℝ) = vMassNorm (q, 1) := by
      simpa using sigmaV_eq_vMassNorm hq (by omega : 1 ≤ 1)
    have hfirst := wave_photon_eigen_through_level S hq.pos (le_of_lt hlevelq)
    rw [wavePhotonEigenvalue_good (by omega : q ≠ p), hσ] at hfirst
    simpa [vHeckeMatrix, realHeckeMatrix] using hfirst
  · have ha2 : 2 ≤ a := by omega
    have hpos : 0 < q ^ a := pow_pos hq.pos _
    have hsmall : q ^ (a - 2) ≤ q ^ a := by
      exact Nat.pow_le_pow_right hq.pos (by omega)
    have hpos2 : 0 < q ^ (a - 2) := pow_pos hq.pos _
    have hfirst := wave_photon_eigen_through_level S hpos (by omega : q ^ a ≤ p)
    have hsecond := wave_photon_eigen_through_level S hpos2
      (by omega : q ^ (a - 2) ≤ p)
    simp only [vHeckeMatrix, if_neg ha1, realHeckeMatrix,
      Matrix.sub_mulVec] at ⊢
    rw [hfirst, hsecond, ← sub_smul]
    rw [wavePhotonEigenvalue_good (by omega : q ^ a ≠ p),
      wavePhotonEigenvalue_good (by omega : q ^ (a - 2) ≠ p)]
    exact congrArg (fun z : ℝ => z • (fun _ : Fin H => (1 : ℝ)))
      (by simpa [ha1] using sigmaV_eq_vMassNorm hq ha)

/-- The common photon vector in the canonical Eichler-normalized coordinates. -/
def packetPhoton {H p : ℕ} {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) : Fin H → ℝ :=
  eichlerNormalization M *ᵥ (fun _ => (1 : ℝ))

/-- Every packet V operator has the same photon line, with eigenvalue its
Plancherel mass norm. This is still a finite class-set identity. -/
theorem packetV_photon_eigen {H p q a : ℕ}
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (hq : q.Prime) (ha : 1 ≤ a) (hlevel : q ^ a < p) :
    packetV S M q a *ᵥ packetPhoton M =
      vMassNorm (q, a) • packetPhoton M := by
  rw [packetV_eq_conj]
  unfold packetPhoton
  simp only [Matrix.mulVec_mulVec]
  have hmatrix :
      eichlerNormalization M * vHeckeMatrix S q a *
          eichlerDenormalization M * eichlerNormalization M =
        eichlerNormalization M * vHeckeMatrix S q a := by
    calc
      _ = eichlerNormalization M * vHeckeMatrix S q a *
            (eichlerDenormalization M * eichlerNormalization M) := by
              simp only [Matrix.mul_assoc]
      _ = _ := by rw [eichlerDenormalization_mul_normalization M]; simp
  rw [hmatrix, ← Matrix.mulVec_mulVec,
    vHeckeMatrix_photon_eigen S hq ha hlevel, Matrix.mulVec_smul]

end

end RHClose.BrandtVPhoton

#print axioms RHClose.BrandtVPhoton.sigmaV_eq_vMassNorm
#print axioms RHClose.BrandtVPhoton.vHeckeMatrix_photon_eigen
#print axioms RHClose.BrandtVPhoton.packetV_photon_eigen
