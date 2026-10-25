import RHClose.HouseholderHorizonLift
import RHClose.WardVClassBound

/-!
The literal moving-shell class contraction, bounded from the existing Ward
supplier.  This is a finite estimate, not a convergence assertion.  It keeps
all V-to-T corrections inside `vClassError` and assumes no Eichler trace law.

Corpus reductions searched first: SpherePacking/ModularForms/QExpansion.lean
and Mathlib/Analysis/Normed/Group/Tannery.lean (dominated sums), with sibling
ClassicalRH, RiemannHypothesis and PrimeNumberTheoremAnd swept for Petersson,
class-number bounds, moving traces and Tannery. The finite arithmetic input
used below is RHClose/WardVClassBound.lean, not the conductor-sensitive older
EichlerTraceTower contract.
-/
namespace RHClose.September26MovingPrimeTrace

open RHClose.InvoluteQToP RHClose.BrandtVEdgeTrace
open RHClose.HouseholderHorizonLift RHClose.WardVClassBound
open scoped BigOperators

noncomputable section

/-- Separable error control contracts with the actual scalar coefficients. -/
theorem abs_scalar_contraction_le {ι : Type*} [Fintype ι]
    (c a : ι → ℝ) (E : ι → ι → ℝ) (D : ℝ)
    (hE : ∀ i j, |E i j| ≤ D * a i * a j) :
    |∑ i, ∑ j, c i * c j * E i j| ≤
      D * (∑ i, |c i| * a i) ^ 2 := by
  calc
    _ ≤ ∑ i, |∑ j, c i * c j * E i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |c i * c j * E i j| := by
      exact Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |c i| * |c j| * (D * a i * a j) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_left (hE i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = D * (∑ i, |c i| * a i) ^ 2 := by
      rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- The existing Ward/rank theorem applies to the SAME shell-evaluated
Householder packet. Its resulting budget has no decaying level factor. -/
theorem abs_householder_class_contraction_le_ward
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H P : ℕ} (S : InvolutedHeckeTower H P)
    (label : ι → ℕ × ℕ) (w : ι → ℝ) (f : ℝ → ℝ)
    (hprime : ∀ i, (label i).1.Prime)
    (hpos : ∀ i, 1 ≤ (label i).2)
    (hlevel : ∀ i, (label i).1 ^ (label i).2 < P)
    (C : ℝ) (hC : 0 ≤ C)
    (hRank : (12 / ((P : ℝ) - 1)) * H ≤ C) :
    let c := householderVCoefficient w
      (fun i => vMass (label i)) (shellEvaluation P label f)
    |∑ i, ∑ j, c i * c j *
      vClassError S (label i).1 (label j).1 (label i).2 (label j).2| ≤
      (4 * C + 2) *
        (∑ i, |c i| * ((label i).1 ^ (label i).2 : ℝ) ^ 2) ^ 2 := by
  dsimp only
  apply abs_scalar_contraction_le
  intro i j
  exact vClassError_bound S (hprime i) (hprime j) (hpos i) (hpos j)
    (hlevel i) (hlevel j) hC hRank

/-- Specialization to the exact lower prime-power labels used by
`normalizedCanonicalLowerWindowCoefficient`, before the common trace
amplitude is absorbed by `normalized_householder_trace_eq_covariance_add_error`. -/
theorem abs_canonical_class_contraction_le_ward
    {H P : ℕ} (S : InvolutedHeckeTower H P)
    (R epsilon : ℝ) (f : ℝ → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hRank : (12 / ((P : ℝ) - 1)) * H ≤ C) :
    let label : lowerPrimePowerLabels P R → ℕ × ℕ := fun qa => qa.1
    let c := householderVCoefficient (lowerShellWeight P R epsilon)
      (fun qa => vMass (label qa)) (shellEvaluation P label f)
    |∑ i, ∑ j, c i * c j *
      vClassError S (label i).1 (label j).1 (label i).2 (label j).2| ≤
      (4 * C + 2) *
        (∑ i, |c i| * ((label i).1 ^ (label i).2 : ℝ) ^ 2) ^ 2 := by
  dsimp only
  apply abs_householder_class_contraction_le_ward S
  · intro qa
    exact (RHClose.PrimePowerLabelSupport.mem_primePowerLabels_iff.mp
      (Finset.mem_filter.mp qa.property).1).2.2.1
  · intro qa
    exact (RHClose.PrimePowerLabelSupport.mem_primePowerLabels_iff.mp
      (Finset.mem_filter.mp qa.property).1).2.2.2.1
  · intro qa
    exact (RHClose.PrimePowerLabelSupport.mem_primePowerLabels_iff.mp
      (Finset.mem_filter.mp qa.property).1).2.2.2.2
  · exact hC
  · exact hRank

end
end RHClose.September26MovingPrimeTrace

#print axioms RHClose.September26MovingPrimeTrace.abs_scalar_contraction_le
#print axioms RHClose.September26MovingPrimeTrace.abs_householder_class_contraction_le_ward
#print axioms RHClose.September26MovingPrimeTrace.abs_canonical_class_contraction_le_ward
