import RHClose.TolerantGlobalTransfer

/-!
The global sharp form of the tolerant Brandt window transfer.

`TolerantGlobalTransfer` weakens the Ramanujan gap `3 - 2√2` to the rational
`1/6` and therefore asks the window lift to retain `3/4` of the Pólya
variance.  Since `(3 - 2√2)(3 + 2√2) = 1`, the sharp retention threshold is

    (1/8) / (3 - 2√2)  =  (3 + 2√2)/8  =  0.72855...

This file keeps the exact constant throughout, so the lift may lose up to
`1 - (3+2√2)/8 = 0.27144...` of the variance instead of `1/4`.

The Ramanujan bound, the cusp condition, the retention and the energy budget
remain hypotheses, exactly as in the tolerant version. Nothing here proves
them and nothing here proves RH.
-/

namespace RHClose.Verification.SharpRamanujanTransfer

open Filter ProbabilityTheory
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.InvoluteQToP RHClose.GoldenDiagonalPencil
open RHClose.PolyaWeightedIdentity RHClose.PolyaProbability
open RHClose.PolyaSpectralGap RHClose.TolerantGlobalTransfer

noncomputable section

theorem sqrt_two_lt : Real.sqrt 2 < 3 / 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2, hs]

theorem gap_pos : (0 : ℝ) < 3 - 2 * Real.sqrt 2 := by
  have := sqrt_two_lt; linarith

/-- `(3 - 2√2)(3 + 2√2) = 1`, so the two constants are exact reciprocals. -/
theorem gap_mul_retention : (3 - 2 * Real.sqrt 2) * ((3 + 2 * Real.sqrt 2) / 8)
    = 1 / 8 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [hs]

/-- **The sharp Ramanujan gap on a cusp vector**, without the `1/6` weakening. -/
theorem sharp_eichlerNormSq_le_two_laplacian
    {H p : ℕ} (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (hp : 2 < p) (v : Fin H → ℝ)
    (hRamanujan :
      |∑ i, ∑ j, (((S.toHeckeTower.T 2 i j : ℤ) : ℝ)) *
        (v i * v j) / M.weight i| ≤
        2 * Real.sqrt 2 * eichlerNormSq M v) :
    (3 - 2 * Real.sqrt 2) * eichlerNormSq M v ≤
      waveLaplacianQuadratic S M v 2 := by
  have hdegree : wavePhotonEigenvalue p 2 = 3 := by
    rw [wavePhotonEigenvalue_good (by omega : 2 ≠ p)]
    have hsigma : ArithmeticFunction.sigma 1 2 = 3 := by decide
    rw [hsigma]; norm_num
  have hnorm : 0 ≤ eichlerNormSq M v := by
    unfold eichlerNormSq
    exact Finset.sum_nonneg fun i _ =>
      div_nonneg (sq_nonneg _) (M.weight_pos i).le
  have hupper := (abs_le.mp hRamanujan).2
  calc
    (3 - 2 * Real.sqrt 2) * eichlerNormSq M v ≤
        3 * eichlerNormSq M v -
          ∑ i, ∑ j, (((S.toHeckeTower.T 2 i j : ℤ) : ℝ)) *
            (v i * v j) / M.weight i := by nlinarith
    _ = waveLaplacianQuadratic S M v 2 := by
        unfold waveLaplacianQuadratic eichlerNormSq
        rw [hdegree]

/-- **RH from the sharp transfer.** The lift need only retain
`(3 + 2√2)/8 ≈ 0.7286` of the Pólya variance, not `3/4`. Every field is a
hypothesis. -/
theorem riemannHypothesis_of_sharpBrandtWindowTransfer
    (height level : ℕ → ℕ)
    (tower : (k : ℕ) → InvolutedHeckeTower (height k) (level k))
    (metric : (k : ℕ) → HeckeEichlerMetric (tower k))
    (lift : (k : ℕ) → (ℝ → ℝ) →ₗ[ℝ] (Fin (height k) → ℝ))
    (level_gt_two : ∀ k, 2 < level k)
    (cusp : ∀ k f, ∑ i, (lift k f) i / (metric k).weight i = 0)
    (ramanujan : ∀ k (v : Fin (height k) → ℝ),
      (∑ i, v i / (metric k).weight i = 0) →
      |∑ i, ∑ j,
        ((((tower k).toHeckeTower.T 2 i j : ℤ) : ℝ)) *
          (v i * v j) / (metric k).weight i| ≤
        2 * Real.sqrt 2 * eichlerNormSq (metric k) v)
    (norm_retention : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      ∃ K : ℕ, ∀ k ≥ K,
        ((3 + 2 * Real.sqrt 2) / 8) * variance f polyaMeasure ≤
          eichlerNormSq (metric k) (lift k f))
    (energy_budget : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      ∃ K : ℕ, ∀ k ≥ K,
        waveLaplacianQuadratic (tower k) (metric k) (lift k f) 2 ≤
          polyaWeightedEnergy f) :
    RiemannHypothesis.RiemannHypothesis := by
  apply sharpGap_iff_rh.mp
  intro x hx f hf
  obtain ⟨K₁, hnorm⟩ := norm_retention x hx f hf
  obtain ⟨K₂, henergy⟩ := energy_budget x hx f hf
  set k := max K₁ K₂ with hk
  have hN := hnorm k (le_max_left _ _)
  have hE := henergy k (le_max_right _ _)
  have hR := ramanujan k (lift k f) (cusp k f)
  have hgap := sharp_eichlerNormSq_le_two_laplacian
    (tower k) (metric k) (level_gt_two k) (lift k f) hR
  have h1 : (3 - 2 * Real.sqrt 2) *
      (((3 + 2 * Real.sqrt 2) / 8) * variance f polyaMeasure) ≤
      (3 - 2 * Real.sqrt 2) * eichlerNormSq (metric k) (lift k f) :=
    mul_le_mul_of_nonneg_left hN gap_pos.le
  rw [← mul_assoc, gap_mul_retention] at h1
  linarith

end

end RHClose.Verification.SharpRamanujanTransfer

#print axioms RHClose.Verification.SharpRamanujanTransfer.gap_mul_retention
#print axioms RHClose.Verification.SharpRamanujanTransfer.sharp_eichlerNormSq_le_two_laplacian
#print axioms RHClose.Verification.SharpRamanujanTransfer.riemannHypothesis_of_sharpBrandtWindowTransfer
