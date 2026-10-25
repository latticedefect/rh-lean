/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.GraphRelativeEntropy
import ClassicalRH.Confluence.EichlerMetric

/-!
# Reverse relative entropy on the concrete Brandt graph

This file instantiates `RHClose.GraphRelativeEntropy` on the checked
15-vertex Brandt matrix `B₂(167)`.  All static hypotheses are discharged from
the literal integer matrix, its proved row sums, and the proved Eichler
relation.

The stationary row weight is defined from the actual Eichler weights by

`π i = 6 / (83 * w i)`.

Thus its entries are `(3, 6, ..., 6, 2, 6, 6, 6) / 83`: class `0` has
Eichler weight `2`, class `11` has weight `3`, and the other classes have
weight `1`.  The normalization is proved below from the literal weight data;
no independently supplied stationary vector or matrix is used.

The final dynamical theorems assume only a positive density and its pointwise
derivative under the finite graph velocity.  They do not construct a global
heat semigroup, assert geometric or physical input, or imply a zeta result.
-/

namespace RHClose.BrandtGraphEntropy

open scoped BigOperators
open Matrix
noncomputable section

/-- The concrete real Brandt matrix, reusing the existing cast of `B167`. -/
abbrev brandtB : Fin 15 → Fin 15 → ℝ :=
  ClassicalRH.Confluence.EichlerMetric.B167R

/-- The normalized reciprocal Eichler weight on the 15 Brandt classes. -/
def brandtPi (i : Fin 15) : ℝ :=
  6 / (83 * ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR i)

/-- Weighted mass of a density on the concrete Brandt graph. -/
def brandtWeightedMass (f : Fin 15 → ℝ) : ℝ :=
  ∑ i, brandtPi i * f i

/-- Reverse logarithmic barrier for the concrete stationary weight. -/
def brandtWeightedLogBarrier (f : Fin 15 → ℝ) : ℝ :=
  RHClose.GraphRelativeEntropy.weightedLogBarrier brandtPi f

/-- Every concrete stationary weight is strictly positive. -/
theorem brandtPi_pos : ∀ i, 0 < brandtPi i := by
  intro i
  unfold brandtPi
  exact div_pos (by norm_num)
    (mul_pos (by norm_num)
      (ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR_pos i))

/-- The reciprocal Eichler weights, scaled by `6 / 83`, sum to one. -/
theorem brandtPi_sum : ∑ i, brandtPi i = 1 := by
  norm_num [brandtPi, ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR,
    ClassicalRH.BrandtData.eichlerWeights, Fin.sum_univ_succ]

/-- Every entry of the real-cast concrete Brandt matrix is nonnegative. -/
theorem brandtB_nonneg : ∀ i j, 0 ≤ brandtB i j := by
  have hZ : ∀ i j : Fin 15, 0 ≤ ClassicalRH.BrandtData.B167 i j := by decide
  intro i j
  change (0 : ℝ) ≤ (ClassicalRH.BrandtData.B167 i j : ℝ)
  exact_mod_cast hZ i j

/-- Every row of the real-cast concrete Brandt matrix sums to three. -/
theorem brandtB_threeRegular : ∀ i, ∑ j, brandtB i j = 3 := by
  intro i
  have h := ClassicalRH.BrandtData.B167_threeRegular i
  change (∑ j, (ClassicalRH.BrandtData.B167 i j : ℝ)) = 3
  exact_mod_cast h

/--
Pointwise form of the real Eichler relation
`B * diagonal w = diagonal w * Bᵀ`.
-/
theorem brandtB_eichler_pointwise :
    ∀ i j, brandtB i j *
        ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR j =
      ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR i * brandtB j i := by
  intro i j
  have h := congrFun
    (congrFun ClassicalRH.Confluence.EichlerMetric.B167R_eichler_relation i) j
  simpa [Matrix.mul_apply, Matrix.diagonal_apply] using h

/-- The reciprocal Eichler weight satisfies detailed balance for `brandtB`. -/
theorem brandt_detailed_balance :
    ∀ i j, brandtPi i * brandtB i j = brandtPi j * brandtB j i := by
  intro i j
  have hi : ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR i ≠ 0 :=
    ne_of_gt (ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR_pos i)
  have hj : ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR j ≠ 0 :=
    ne_of_gt (ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR_pos j)
  have h := brandtB_eichler_pointwise i j
  unfold brandtPi
  field_simp [hi, hj]
  nlinarith

/-- Row regularity rewrites the density velocity as `B f - 3 f`. -/
theorem brandt_densityVelocity_eq (f : Fin 15 → ℝ) (i : Fin 15) :
    RHClose.GraphRelativeEntropy.densityVelocity brandtB f i =
      (∑ j, brandtB i j * f j) - 3 * f i := by
  unfold RHClose.GraphRelativeEntropy.densityVelocity
  calc
    (∑ j, brandtB i j * (f j - f i)) =
        ∑ j, (brandtB i j * f j - brandtB i j * f i) := by
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = (∑ j, brandtB i j * f j) - ∑ j, brandtB i j * f i := by
          rw [Finset.sum_sub_distrib]
    _ = (∑ j, brandtB i j * f j) - (∑ j, brandtB i j) * f i := by
          rw [Finset.sum_mul]
    _ = (∑ j, brandtB i j * f j) - 3 * f i := by
          rw [brandtB_threeRegular i]

/-- The constant-one density is stationary under the Brandt graph velocity. -/
theorem brandt_densityVelocity_one :
    RHClose.GraphRelativeEntropy.densityVelocity brandtB (fun _ => 1) = 0 := by
  funext i
  rw [brandt_densityVelocity_eq]
  simp only [mul_one, brandtB_threeRegular i, sub_self, Pi.zero_apply]

/-- Detailed balance makes the weighted sum of every density velocity vanish. -/
theorem brandt_weightedMass_velocity (f : Fin 15 → ℝ) :
    ∑ i, brandtPi i *
      RHClose.GraphRelativeEntropy.densityVelocity brandtB f i = 0 := by
  let S := ∑ i, ∑ j, (brandtPi i * brandtB i j) * (f j - f i)
  have hexpand :
      (∑ i, brandtPi i *
        RHClose.GraphRelativeEntropy.densityVelocity brandtB f i) = S := by
    dsimp only [S]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [RHClose.GraphRelativeEntropy.densityVelocity, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hswap :
      S = ∑ i, ∑ j, (brandtPi j * brandtB j i) * (f i - f j) := by
    dsimp only [S]
    rw [Finset.sum_comm]
  have havg :
      S = (1 / 2 : ℝ) * ∑ i, ∑ j,
        ((brandtPi i * brandtB i j) * (f j - f i) +
         (brandtPi j * brandtB j i) * (f i - f j)) := by
    calc
      S = (1 / 2 : ℝ) *
          (S + ∑ i, ∑ j, (brandtPi j * brandtB j i) * (f i - f j)) := by
            rw [← hswap]
            ring
      _ = _ := by
        dsimp only [S]
        simp only [Finset.sum_add_distrib]
  rw [hexpand, havg]
  simp_rw [brandt_detailed_balance]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  ring

/-- A curve following the Brandt density velocity preserves weighted mass to first order. -/
theorem hasDerivAt_brandtWeightedMass (f : Fin 15 → ℝ → ℝ) (t : ℝ)
    (hderiv : ∀ i, HasDerivAt (f i)
      (RHClose.GraphRelativeEntropy.densityVelocity brandtB
        (fun k => f k t) i) t) :
    HasDerivAt (fun s => brandtWeightedMass (fun i => f i s)) 0 t := by
  have hterm (i : Fin 15) :
      HasDerivAt (fun s => brandtPi i * f i s)
        (brandtPi i *
          RHClose.GraphRelativeEntropy.densityVelocity brandtB
            (fun k => f k t) i) t :=
    (hderiv i).const_mul (brandtPi i)
  have hsum := HasDerivAt.sum (u := Finset.univ) (fun i hi => hterm i)
  change HasDerivAt (fun s => ∑ i, brandtPi i * f i s) 0 t
  convert hsum using 1
  exact (brandt_weightedMass_velocity (fun i => f i t)).symm

/-- Exact logarithmic-barrier dissipation on the concrete Brandt graph. -/
theorem hasDerivAt_brandtWeightedLogBarrier (f : Fin 15 → ℝ → ℝ) (t : ℝ)
    (hpos : ∀ i, 0 < f i t)
    (hderiv : ∀ i, HasDerivAt (f i)
      (RHClose.GraphRelativeEntropy.densityVelocity brandtB
        (fun k => f k t) i) t) :
    HasDerivAt (fun s => brandtWeightedLogBarrier (fun i => f i s))
      (-(1 / 2 : ℝ) * ∑ i, ∑ j,
        (brandtPi i * brandtB i j) * (f i t - f j t) ^ 2 /
          (f i t * f j t)) t := by
  simpa only [brandtWeightedLogBarrier] using
    RHClose.GraphRelativeEntropy.hasDerivAt_weightedLogBarrier
      brandtPi brandtB f t brandt_detailed_balance hpos hderiv

/-- Derivative form of the exact Brandt logarithmic-barrier identity. -/
theorem deriv_brandtWeightedLogBarrier (f : Fin 15 → ℝ → ℝ) (t : ℝ)
    (hpos : ∀ i, 0 < f i t)
    (hderiv : ∀ i, HasDerivAt (f i)
      (RHClose.GraphRelativeEntropy.densityVelocity brandtB
        (fun k => f k t) i) t) :
    deriv (fun s => brandtWeightedLogBarrier (fun i => f i s)) t =
      -(1 / 2 : ℝ) * ∑ i, ∑ j,
        (brandtPi i * brandtB i j) * (f i t - f j t) ^ 2 /
          (f i t * f j t) :=
  (hasDerivAt_brandtWeightedLogBarrier f t hpos hderiv).deriv

/--
The concrete Brandt logarithmic barrier has nonpositive derivative along every
positive curve satisfying the graph velocity equation at the evaluation time.
-/
theorem deriv_brandtWeightedLogBarrier_nonpos (f : Fin 15 → ℝ → ℝ) (t : ℝ)
    (hpos : ∀ i, 0 < f i t)
    (hderiv : ∀ i, HasDerivAt (f i)
      (RHClose.GraphRelativeEntropy.densityVelocity brandtB
        (fun k => f k t) i) t) :
    deriv (fun s => brandtWeightedLogBarrier (fun i => f i s)) t ≤ 0 := by
  simpa only [brandtWeightedLogBarrier] using
    RHClose.GraphRelativeEntropy.deriv_weightedLogBarrier_nonpos
      brandtPi brandtB f t (fun i => (brandtPi_pos i).le) brandtB_nonneg
      brandt_detailed_balance hpos hderiv

end

end RHClose.BrandtGraphEntropy
