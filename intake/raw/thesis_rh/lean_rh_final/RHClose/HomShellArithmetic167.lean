/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.HomShellFinite167
import RHClose.BrandtGraphEntropy
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Arithmetic meaning of the certified degree-two shells at p = 167

This file identifies the literal integral quadratic shells with reduced-norm-two
shells in explicit rational quaternion lattices.  It then rewrites the concrete
Brandt Dirichlet forms in terms of their certified shell cardinalities.

The statements concern the 225 saved bases themselves.  They do not assert that
the source bases exhaust the right-ideal classes of a maximal order.
-/

namespace RHClose.HomShellArithmetic167

open scoped BigOperators Matrix
open Matrix
open RHClose.HomShellData167
open RHClose.HomShellFinite167

noncomputable section

/-- The ambient rational quaternion algebra with Hilbert symbol `(-1,-167)`. -/
abbrev AmbientQuaternion := QuaternionAlgebra ℚ (-1) 0 (-167)

/-- Reduced norm in the ambient quaternion algebra. -/
def reducedNorm (x : AmbientQuaternion) : ℚ :=
  (x * star x).re

/-- The reduced norm is the positive diagonal form in `1,i,j,k` coordinates. -/
theorem reducedNorm_eq_coordinates (x : AmbientQuaternion) :
    reducedNorm x =
      x.re ^ 2 + x.imI ^ 2 + 167 * x.imJ ^ 2 + 167 * x.imK ^ 2 := by
  simp [reducedNorm, pow_two]
  ring

/-- Integral ambient coordinates of a saved-basis coefficient vector. -/
def coefficientCoordinates (i j : ClassIndex) (z : Coordinate → ℤ) : Coordinate → ℤ :=
  fun a => ∑ k, homBasis i j k a * z k

/-- The quaternion having the saved-basis coefficient vector `z`. -/
def beta (i j : ClassIndex) (z : Coordinate → ℤ) : AmbientQuaternion :=
  (QuaternionAlgebra.linearEquivTuple (-1 : ℚ) 0 (-167)).symm
    (fun a => (coefficientCoordinates i j z a : ℚ))

/-- The integral diagonal norm polynomial of the saved-basis coordinates. -/
private def basisNormValue (i j : ClassIndex) (z : Coordinate → ℤ) : ℤ :=
  ∑ a, normDiagonal a a * (coefficientCoordinates i j z a) ^ 2

private theorem reducedNorm_beta_eq_basisNormValue
    (i j : ClassIndex) (z : Coordinate → ℤ) :
    reducedNorm (beta i j z) = (basisNormValue i j z : ℚ) := by
  rw [reducedNorm_eq_coordinates]
  simp [beta, basisNormValue, coefficientCoordinates, normDiagonal, normWeight,
    Fin.sum_univ_four]

private theorem latticeNorm_mul_quadraticValue_eq_two_basisNormValue
    (i j : ClassIndex) (z : Coordinate → ℤ) :
    latticeNorm i j * RHClose.quadraticValue (hessian i j) z =
      2 * basisNormValue i j z := by
  simpa [basisNormValue, coefficientCoordinates] using
    RHClose.scaled_quadraticValue_eq_sum_sq
      (hessian i j) (homBasis i j) (fun a => normDiagonal a a) z
      (latticeNorm i j) (hessian_factorization_pointwise i j)

/-- Normalized reduced norm on the explicit saved-basis lattice. -/
def normalizedReducedNorm (i j : ClassIndex) (z : Coordinate → ℤ) : ℚ :=
  reducedNorm (beta i j z) / (latticeNorm i j : ℚ)

/-- The saved Hessian is twice the normalized reduced-norm Gram matrix. -/
theorem normalizedReducedNorm_eq_quadraticValue_div_two
    (i j : ClassIndex) (z : Coordinate → ℤ) :
    normalizedReducedNorm i j z =
      (RHClose.quadraticValue (hessian i j) z : ℚ) / 2 := by
  rw [normalizedReducedNorm, reducedNorm_beta_eq_basisNormValue]
  have hN : (latticeNorm i j : ℚ) ≠ 0 := by
    exact_mod_cast ne_of_gt (latticeNorm_pos i j)
  have h := latticeNorm_mul_quadraticValue_eq_two_basisNormValue i j z
  have hQ :
      (latticeNorm i j : ℚ) *
          (RHClose.quadraticValue (hessian i j) z : ℚ) =
        2 * (basisNormValue i j z : ℚ) := by
    exact_mod_cast h
  field_simp [hN]
  nlinarith

/-- Distinct coefficient vectors give distinct ambient quaternions. -/
theorem beta_injective (i j : ClassIndex) : Function.Injective (beta i j) := by
  intro z z' hbeta
  have hcoordsQ :
      (fun a => (coefficientCoordinates i j z a : ℚ)) =
        fun a => (coefficientCoordinates i j z' a : ℚ) := by
    have h := congrArg
      (QuaternionAlgebra.linearEquivTuple (-1 : ℚ) 0 (-167)) hbeta
    simpa only [beta, LinearEquiv.apply_symm_apply] using h
  have hmul : (homBasis i j)ᵀ *ᵥ z = (homBasis i j)ᵀ *ᵥ z' := by
    funext a
    have ha := congrFun hcoordsQ a
    exact_mod_cast ha
  have hdet : Matrix.det ((homBasis i j)ᵀ) ≠ 0 := by
    simpa only [Matrix.det_transpose] using homBasis_det_ne_zero i j
  have hzero : (homBasis i j)ᵀ *ᵥ (z - z') = 0 := by
    rw [Matrix.mulVec_sub, hmul, sub_self]
  have := Matrix.eq_zero_of_mulVec_eq_zero hdet hzero
  exact sub_eq_zero.mp this

/-- The finite shell consists exactly of normalized reduced-norm-two coefficients. -/
theorem mem_homShell_iff_normalizedReducedNorm_eq_two
    (i j : ClassIndex) (z : Coordinate → ℤ) :
    z ∈ homShell i j ↔ normalizedReducedNorm i j z = 2 := by
  rw [mem_homShell_iff, normalizedReducedNorm_eq_quadraticValue_div_two]
  constructor
  · intro h
    rw [h]
    norm_num
  · intro h
    have hQ : (RHClose.quadraticValue (hessian i j) z : ℚ) = 4 := by
      linarith
    exact_mod_cast hQ

/-- The actual quaternion vectors represented by the certified coefficient shell. -/
noncomputable def quaternionShell (i j : ClassIndex) : Finset AmbientQuaternion := by
  classical
  exact (homShell i j).image (beta i j)

/-- Membership in the quaternion shell has an exact normalized-norm-two witness. -/
theorem mem_quaternionShell_iff (i j : ClassIndex) (x : AmbientQuaternion) :
    x ∈ quaternionShell i j ↔
      ∃ z : Coordinate → ℤ, normalizedReducedNorm i j z = 2 ∧ beta i j z = x := by
  classical
  simp only [quaternionShell, Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, (mem_homShell_iff_normalizedReducedNorm_eq_two i j z).mp hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, (mem_homShell_iff_normalizedReducedNorm_eq_two i j z).mpr hz, rfl⟩

/-- The actual quaternion norm-two shell has the certified Brandt cardinality. -/
theorem quaternionShell_card_eq_brandt (i j : ClassIndex) :
    ((quaternionShell i j).card : ℤ) =
      2 * ClassicalRH.BrandtData.eichlerWeights j *
        ClassicalRH.BrandtData.B167 i j := by
  classical
  rw [quaternionShell, Finset.card_image_of_injective _ (beta_injective i j)]
  exact homShell_card_eq_brandt i j

private theorem quaternionShell_card_real_eq_brandt (i j : ClassIndex) :
    ((quaternionShell i j).card : ℝ) =
      2 * ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR j *
        RHClose.BrandtGraphEntropy.brandtB i j := by
  change ((quaternionShell i j).card : ℝ) =
    2 * (ClassicalRH.BrandtData.eichlerWeights j : ℝ) *
      (ClassicalRH.BrandtData.B167 i j : ℝ)
  exact_mod_cast quaternionShell_card_eq_brandt i j

/-- Shell form of one raw Brandt conductance `π_i B_ij`. -/
theorem brandtConductance_eq_quaternionShell (i j : ClassIndex) :
    RHClose.BrandtGraphEntropy.brandtPi i *
        RHClose.BrandtGraphEntropy.brandtB i j =
      (3 / 83 : ℝ) *
        (((quaternionShell i j).card : ℝ) /
          (ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR i *
            ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR j)) := by
  rw [quaternionShell_card_real_eq_brandt]
  have hi := ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR_pos i
  have hj := ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR_pos j
  unfold RHClose.BrandtGraphEntropy.brandtPi
  field_simp [ne_of_gt hi, ne_of_gt hj]
  ring

/-- Raw Brandt Dirichlet energy. -/
def rawBrandtDirichlet (h : ClassIndex → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j,
    (RHClose.BrandtGraphEntropy.brandtPi i *
      RHClose.BrandtGraphEntropy.brandtB i j) * (h i - h j) ^ 2

/-- Weighted degree-two quaternion-shell energy. -/
def quaternionShellEnergy (h : ClassIndex → ℝ) : ℝ :=
  ∑ i, ∑ j,
    (((quaternionShell i j).card : ℝ) /
      (ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR i *
        ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR j)) * (h i - h j) ^ 2

/-- The raw Brandt energy is `3/166` times its certified quaternion-shell form. -/
theorem rawBrandtDirichlet_eq_quaternionShellEnergy (h : ClassIndex → ℝ) :
    rawBrandtDirichlet h = (3 / 166 : ℝ) * quaternionShellEnergy h := by
  unfold rawBrandtDirichlet quaternionShellEnergy
  simp_rw [brandtConductance_eq_quaternionShell]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

/-- Dirichlet energy for the row-stochastic normalization `B/3`. -/
def normalizedBrandtDirichlet (h : ClassIndex → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j,
    (RHClose.BrandtGraphEntropy.brandtPi i *
      (RHClose.BrandtGraphEntropy.brandtB i j / 3)) * (h i - h j) ^ 2

/-- The normalized Brandt energy is `1/166` times the same quaternion-shell form. -/
theorem normalizedBrandtDirichlet_eq_quaternionShellEnergy (h : ClassIndex → ℝ) :
    normalizedBrandtDirichlet h = (1 / 166 : ℝ) * quaternionShellEnergy h := by
  unfold normalizedBrandtDirichlet quaternionShellEnergy
  have hconductance (i j : ClassIndex) : RHClose.BrandtGraphEntropy.brandtPi i *
      (RHClose.BrandtGraphEntropy.brandtB i j / 3) =
        (1 / 83 : ℝ) *
          (((quaternionShell i j).card : ℝ) /
            (ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR i *
              ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR j)) := by
    calc
      RHClose.BrandtGraphEntropy.brandtPi i *
          (RHClose.BrandtGraphEntropy.brandtB i j / 3) =
          (RHClose.BrandtGraphEntropy.brandtPi i *
            RHClose.BrandtGraphEntropy.brandtB i j) / 3 := by ring
      _ = ((3 / 83 : ℝ) *
          (((quaternionShell i j).card : ℝ) /
            (ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR i *
              ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR j))) / 3 := by
            rw [brandtConductance_eq_quaternionShell i j]
      _ = _ := by ring
  simp_rw [hconductance]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

end

end RHClose.HomShellArithmetic167
