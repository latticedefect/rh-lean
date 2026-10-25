/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Reverse relative entropy on a finite reversible graph

This file proves the exact dissipation identity for a positive density evolving
under a finite reversible graph generator.  It is a finite-dimensional
calculation and makes no Riemann-hypothesis assertion.

If every `π i` is positive, `∑ i, π i = 1`, `∑ i, π i * f i = 1`, and
`p i = π i * f i`, then `weightedLogBarrier π f` is the reverse relative
entropy `D(π || p)`.  The derivative theorem itself needs neither
normalization identity; it does not prove that `π` or `p` is a probability
distribution.

For the Brandt graph convention motivating this statement, `B` acts on row
densities through `∑ j, B i j * (f j - f i)`, and detailed balance is
`π i * B i j = π j * B j i`.  In particular, the stationary row weight
arising from `B D = D Bᵀ` is proportional to the reciprocal diagonal weight.
-/

namespace RHClose.GraphRelativeEntropy

open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I]

/-- Velocity of a density under the row-generator convention. -/
def densityVelocity (B : I → I → ℝ) (f : I → ℝ) (i : I) : ℝ :=
  ∑ j, B i j * (f j - f i)

/-- The finite logarithmic barrier `-∑ i, π i log (f i)`. -/
def weightedLogBarrier (π f : I → ℝ) : ℝ :=
  -(∑ i, π i * Real.log (f i))

private theorem drift_eq_dissipation (π : I → ℝ) (B : I → I → ℝ) (f : I → ℝ)
    (hbalance : ∀ i j, π i * B i j = π j * B j i)
    (hpos : ∀ i, 0 < f i) :
    (∑ i, π i * densityVelocity B f i / f i) =
      (1 / 2 : ℝ) * ∑ i, ∑ j,
        (π i * B i j) * (f i - f j) ^ 2 / (f i * f j) := by
  have hne (i : I) : f i ≠ 0 := ne_of_gt (hpos i)
  have hexpand :
      (∑ i, π i * densityVelocity B f i / f i) =
        ∑ i, ∑ j, (π i * B i j) * (f j - f i) / f i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [densityVelocity, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hswap :
      (∑ i, ∑ j, (π i * B i j) * (f j - f i) / f i) =
        ∑ i, ∑ j, (π i * B i j) * (f i - f j) / f j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [← hbalance i j]
  rw [hexpand]
  calc
    (∑ i, ∑ j, (π i * B i j) * (f j - f i) / f i) =
        (1 / 2 : ℝ) *
          ((∑ i, ∑ j, (π i * B i j) * (f j - f i) / f i) +
           (∑ i, ∑ j, (π i * B i j) * (f i - f j) / f j)) := by
          rw [← hswap]
          ring
    _ = (1 / 2 : ℝ) * ∑ i, ∑ j,
        ((π i * B i j) * (f j - f i) / f i +
         (π i * B i j) * (f i - f j) / f j) := by
          simp only [Finset.sum_add_distrib]
    _ = (1 / 2 : ℝ) * ∑ i, ∑ j,
        (π i * B i j) * (f i - f j) ^ 2 / (f i * f j) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          field_simp [hne i, hne j]
          ring

/-- The reverse relative entropy dissipation identity for a reversible graph. -/
theorem hasDerivAt_weightedLogBarrier
    (π : I → ℝ) (B : I → I → ℝ) (f : I → ℝ → ℝ) (t : ℝ)
    (hbalance : ∀ i j, π i * B i j = π j * B j i)
    (hpos : ∀ i, 0 < f i t)
    (hderiv : ∀ i, HasDerivAt (f i) (densityVelocity B (fun k => f k t) i) t) :
    HasDerivAt (fun s => weightedLogBarrier π (fun i => f i s))
      (-(1 / 2 : ℝ) * ∑ i, ∑ j,
        (π i * B i j) * (f i t - f j t) ^ 2 / (f i t * f j t)) t := by
  have hterm (i : I) :
      HasDerivAt (fun s => π i * Real.log (f i s))
        (π i * (densityVelocity B (fun k => f k t) i / f i t)) t :=
    ((hderiv i).log (ne_of_gt (hpos i))).const_mul (π i)
  have hsum := HasDerivAt.sum (u := Finset.univ) (fun i hi => hterm i)
  have hdiss := drift_eq_dissipation π B (fun i => f i t) hbalance hpos
  have hdiss' :
      (∑ i, π i * (densityVelocity B (fun k => f k t) i / f i t)) =
        (1 / 2 : ℝ) * ∑ i, ∑ j,
          (π i * B i j) * (f i t - f j t) ^ 2 / (f i t * f j t) := by
    rw [← hdiss]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  change HasDerivAt (fun s => -(∑ i, π i * Real.log (f i s))) _ t
  convert hsum.neg using 1
  · ext s
    simp [Finset.sum_apply]
  · rw [hdiss']
    ring

/-- The derivative form of `hasDerivAt_weightedLogBarrier`. -/
theorem deriv_weightedLogBarrier
    (π : I → ℝ) (B : I → I → ℝ) (f : I → ℝ → ℝ) (t : ℝ)
    (hbalance : ∀ i j, π i * B i j = π j * B j i)
    (hpos : ∀ i, 0 < f i t)
    (hderiv : ∀ i, HasDerivAt (f i) (densityVelocity B (fun k => f k t) i) t) :
    deriv (fun s => weightedLogBarrier π (fun i => f i s)) t =
      -(1 / 2 : ℝ) * ∑ i, ∑ j,
        (π i * B i j) * (f i t - f j t) ^ 2 / (f i t * f j t) :=
  (hasDerivAt_weightedLogBarrier π B f t hbalance hpos hderiv).deriv

/-- Nonnegative weights and rates make the reverse relative entropy nonincreasing. -/
theorem deriv_weightedLogBarrier_nonpos
    (π : I → ℝ) (B : I → I → ℝ) (f : I → ℝ → ℝ) (t : ℝ)
    (hπ : ∀ i, 0 ≤ π i) (hB : ∀ i j, 0 ≤ B i j)
    (hbalance : ∀ i j, π i * B i j = π j * B j i)
    (hpos : ∀ i, 0 < f i t)
    (hderiv : ∀ i, HasDerivAt (f i) (densityVelocity B (fun k => f k t) i) t) :
    deriv (fun s => weightedLogBarrier π (fun i => f i s)) t ≤ 0 := by
  rw [deriv_weightedLogBarrier π B f t hbalance hpos hderiv]
  apply mul_nonpos_of_nonpos_of_nonneg
  · norm_num
  · apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    exact div_nonneg
      (mul_nonneg (mul_nonneg (hπ i) (hB i j)) (sq_nonneg _))
      (mul_nonneg (le_of_lt (hpos i)) (le_of_lt (hpos j)))

/--
The logarithmic barrier is nonnegative for normalized nonnegative weights and
normalized positive density.  These normalization hypotheses are deliberately
separate from the derivative theorem.
-/
theorem weightedLogBarrier_nonneg
    (π f : I → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (hπsum : ∑ i, π i = 1) (hmass : ∑ i, π i * f i = 1)
    (hpos : ∀ i, 0 < f i) :
    0 ≤ weightedLogBarrier π f := by
  have hlog :
      (∑ i, π i * Real.log (f i)) ≤ ∑ i, π i * (f i - 1) := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hpos i)) (hπ i)
  have hrhs : (∑ i, π i * (f i - 1)) = 0 := by
    calc
      (∑ i, π i * (f i - 1)) =
          (∑ i, π i * f i) - ∑ i, π i := by
            simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      _ = 0 := by rw [hmass, hπsum]; ring
  unfold weightedLogBarrier
  rw [hrhs] at hlog
  linarith

end

end RHClose.GraphRelativeEntropy
