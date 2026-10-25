import RHClose.PolyaSpectralGap
import RHClose.InvoluteQToP
import RHClose.GoldenDiagonalPencil

/-!
# A one-sided global transfer using the Ramanujan margin

The exact-norm/exact-energy limits in the existing window-lift interfaces
are stronger than the Pólya gap needs.  The raw `q=2` cusp Laplacian has
Ramanujan gap `3-2√2 > 1/6`.  Consequently a *single level-fixed linear*
window lift retaining at least `3/4` of Pólya variance while keeping its
Brandt energy no larger than Pólya energy suffices:

`(1/8) Var = (1/6)(3/4) Var ≤ (1/6) N ≤ D ≤ E`.

The transfer and the all-level Ramanujan quadratic bound are explicit fields
below, not constructed by this module.  In particular, this is a weaker
target for the arithmetic theta/Heegner map, not an RH proof.
-/

namespace RHClose.TolerantGlobalTransfer

open Filter ProbabilityTheory
open scoped Topology BigOperators
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.InvoluteQToP RHClose.GoldenDiagonalPencil
open RHClose.PolyaWeightedIdentity RHClose.PolyaProbability
open RHClose.PolyaSpectralGap

noncomputable section

theorem one_sixth_le_raw_two_gap :
    (1 / 6 : ℝ) ≤ 3 - 2 * Real.sqrt 2 := by
  have hs : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
  by_contra h
  have hgt : (17 / 12 : ℝ) < Real.sqrt 2 := by linarith
  nlinarith [sq_nonneg (Real.sqrt (2 : ℝ) - 17 / 12)]

/-- A supplied Ramanujan bound on a cusp vector gives a rational `1/6`
lower bound for the unnormalized `q=2` Brandt Laplacian. -/
theorem one_sixth_eichlerNormSq_le_two_laplacian
    {H p : ℕ} (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (hp : 2 < p) (v : Fin H → ℝ)
    (hRamanujan :
      |∑ i, ∑ j, (((S.toHeckeTower.T 2 i j : ℤ) : ℝ)) *
        (v i * v j) / M.weight i| ≤
        2 * Real.sqrt 2 * eichlerNormSq M v) :
    (1 / 6 : ℝ) * eichlerNormSq M v ≤
      waveLaplacianQuadratic S M v 2 := by
  have hdegree : wavePhotonEigenvalue p 2 = 3 := by
    rw [wavePhotonEigenvalue_good (by omega : 2 ≠ p)]
    have hsigma : ArithmeticFunction.sigma 1 2 = 3 := by decide
    rw [hsigma]
    norm_num
  have hnorm : 0 ≤ eichlerNormSq M v := by
    unfold eichlerNormSq
    exact Finset.sum_nonneg fun i _ =>
      div_nonneg (sq_nonneg _) (M.weight_pos i).le
  have hupper := (abs_le.mp hRamanujan).2
  have hconst := one_sixth_le_raw_two_gap
  calc
    (1 / 6 : ℝ) * eichlerNormSq M v ≤
        (3 - 2 * Real.sqrt 2) * eichlerNormSq M v :=
      mul_le_mul_of_nonneg_right hconst hnorm
    _ ≤ 3 * eichlerNormSq M v -
        ∑ i, ∑ j, (((S.toHeckeTower.T 2 i j : ℤ) : ℝ)) *
          (v i * v j) / M.weight i := by nlinarith
    _ = waveLaplacianQuadratic S M v 2 := by
      unfold waveLaplacianQuadratic eichlerNormSq
      rw [hdegree]

/-- A cofinal family of actual Hecke carriers with one linear window lift
per level.  The two comparison fields are one-sided and eventual, rather
than exact limits.  The same lift appears in the norm and energy fields. -/
structure TolerantBrandtWindowTransfer where
  height : ℕ → ℕ
  level : ℕ → ℕ
  tower : (k : ℕ) → InvolutedHeckeTower (height k) (level k)
  metric : (k : ℕ) → HeckeEichlerMetric (tower k)
  lift : (k : ℕ) → (ℝ → ℝ) →ₗ[ℝ] (Fin (height k) → ℝ)
  cofinal : Tendsto level atTop atTop
  level_gt_two : ∀ k, 2 < level k
  cusp : ∀ k f, ∑ i, (lift k f) i / (metric k).weight i = 0
  ramanujan : ∀ k (v : Fin (height k) → ℝ),
    (∑ i, v i / (metric k).weight i = 0) →
    |∑ i, ∑ j,
      ((((tower k).toHeckeTower.T 2 i j : ℤ) : ℝ)) *
        (v i * v j) / (metric k).weight i| ≤
      2 * Real.sqrt 2 * eichlerNormSq (metric k) v
  norm_retention : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
    ∃ K : ℕ, ∀ k ≥ K,
      (3 / 4 : ℝ) * variance f polyaMeasure ≤
        eichlerNormSq (metric k) (lift k f)
  energy_budget : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
    ∃ K : ℕ, ∀ k ≥ K,
      waveLaplacianQuadratic (tower k) (metric k) (lift k f) 2 ≤
        polyaWeightedEnergy f

/-- The one-sided transfer is enough for the exact Pólya gap and RH.
Neither comparison field is discharged here. -/
theorem riemannHypothesis_of_tolerantBrandtWindowTransfer
    (T : TolerantBrandtWindowTransfer) :
    RiemannHypothesis.RiemannHypothesis := by
  apply sharpGap_iff_rh.mp
  intro x hx f hf
  obtain ⟨K₁, hnorm⟩ := T.norm_retention x hx f hf
  obtain ⟨K₂, henergy⟩ := T.energy_budget x hx f hf
  let k := max K₁ K₂
  have hN := hnorm k (le_max_left _ _)
  have hE := henergy k (le_max_right _ _)
  have hR := T.ramanujan k (T.lift k f) (T.cusp k f)
  have hgap := one_sixth_eichlerNormSq_le_two_laplacian
    (T.tower k) (T.metric k) (T.level_gt_two k) (T.lift k f) hR
  linarith

end

end RHClose.TolerantGlobalTransfer

#print axioms RHClose.TolerantGlobalTransfer.one_sixth_le_raw_two_gap
#print axioms RHClose.TolerantGlobalTransfer.one_sixth_eichlerNormSq_le_two_laplacian
#print axioms RHClose.TolerantGlobalTransfer.riemannHypothesis_of_tolerantBrandtWindowTransfer
