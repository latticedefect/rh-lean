import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Domination for moving finite trace contractions

A finite matrix packet may gain new indices at every outer level. Pointwise
decay of each fixed coefficient still controls the moving double sum when
the coefficients have a separable summable majorant. This is the exact
analytic step needed to replace an unrestricted Eichler trace formula by
fixed-index information and a Ward bound.
-/

namespace RHClose.MovingDoubleSumConvergence

open Filter
open scoped Topology BigOperators

noncomputable section

theorem tendsto_moving_double_sum_zero {ι : Type*} [DecidableEq ι]
    (s : ℕ → Finset ι) (F : ℕ → ι → ι → ℝ)
    (w : ι → ℝ) (hw : Summable w) (hw0 : ∀ i, 0 ≤ w i)
    (C : ℝ) (hC : 0 ≤ C)
    (hpoint : ∀ i j, Tendsto (fun k => F k i j) atTop (nhds 0))
    (hbound : ∀ k, ∀ i ∈ s k, ∀ j ∈ s k,
      |F k i j| ≤ C * w i * w j) :
    Tendsto (fun k => ∑ i ∈ s k, ∑ j ∈ s k, F k i j)
      atTop (nhds 0) := by
  classical
  let bound : ι × ι → ℝ := fun ij => C * w ij.1 * w ij.2
  have hsum : Summable bound := by
    have hp : Summable (fun ij : ι × ι => w ij.1 * w ij.2) :=
      hw.mul_of_nonneg hw hw0 hw0
    simpa [bound, mul_assoc] using hp.mul_left C
  let summand : ℕ → ι × ι → ℝ := fun k ij =>
    if ij.1 ∈ s k ∧ ij.2 ∈ s k then F k ij.1 ij.2 else 0
  have hpoint' (ij : ι × ι) :
      Tendsto (fun k => summand k ij) atTop (nhds 0) := by
    apply squeeze_zero_norm (a := fun k => |F k ij.1 ij.2|)
    · intro k
      simp only [summand, Real.norm_eq_abs]
      split_ifs <;> simp
    · simpa only [Real.norm_eq_abs] using
        (tendsto_zero_iff_norm_tendsto_zero.mp (hpoint ij.1 ij.2))
  have hbound' : ∀ᶠ k : ℕ in atTop, ∀ ij : ι × ι,
      ‖summand k ij‖ ≤ bound ij := by
    apply Eventually.of_forall
    intro k ij
    simp only [summand, Real.norm_eq_abs]
    split_ifs with h
    · exact hbound k ij.1 h.1 ij.2 h.2
    · simpa using (mul_nonneg (mul_nonneg hC (hw0 ij.1)) (hw0 ij.2))
  have hlim := tendsto_tsum_of_dominated_convergence hsum hpoint' hbound'
  have hsum_eq (k : ℕ) :
      (∑' ij : ι × ι, summand k ij) =
        ∑ i ∈ s k, ∑ j ∈ s k, F k i j := by
    rw [tsum_eq_sum (s := (s k).product (s k))]
    · calc
        (∑ b ∈ (s k).product (s k), summand k b) =
            ∑ i ∈ s k, ∑ j ∈ s k, summand k (i, j) :=
          Finset.sum_product (s k) (s k) (summand k)
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          simp [summand, hi, hj]
    · intro ij hij
      have h : ¬ (ij.1 ∈ s k ∧ ij.2 ∈ s k) := by
        simpa [Finset.mem_product] using hij
      simp [summand, h]
  simpa only [hsum_eq, tsum_zero] using hlim

end
end RHClose.MovingDoubleSumConvergence

#print axioms RHClose.MovingDoubleSumConvergence.tendsto_moving_double_sum_zero
