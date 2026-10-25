/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.BrandtGraphEntropy

/-!
# Obstruction to the naive squared Brandt flow

For the concrete Brandt matrix, let

`K = -(3 I - B₂(167))²`.

The Ward mode survives: every row of `K` sums to zero.  Nevertheless `K`
is not a Markov generator because its off-diagonal entry `K 0 2` is `-2`.
The stronger exact witness below gives a strictly positive density of normalized
Brandt mass for which

`-∑ i, π i * (K f) i / f i > 0`.

This is the instantaneous derivative expression for the reverse logarithmic
barrier along a hypothetical curve with velocity `K f`.  Hence the naive
squared flow is not universally reverse-entropy dissipative.  This finite
matrix obstruction neither constructs such a global flow nor rules out other
scalar, unitary, or double-copy dynamics, and it makes no zeta assertion.
-/

namespace RHClose.BrandtSquaredFlowObstruction

open scoped BigOperators
open Matrix
noncomputable section

private def brandtLZ : Matrix (Fin 15) (Fin 15) ℤ :=
  (3 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ) -
    ClassicalRH.BrandtData.B167

/-- The naive squared generator over the integers. -/
def brandtSquaredKZ : Matrix (Fin 15) (Fin 15) ℤ :=
  -(brandtLZ ^ 2)

/-- The real-cast naive squared generator `-(3 I - B₂(167))²`. -/
def brandtSquaredK : Matrix (Fin 15) (Fin 15) ℝ :=
  brandtSquaredKZ.map (Int.cast : ℤ → ℝ)

/-- The concrete off-diagonal entry `K 0 2` is negative. -/
theorem brandtSquaredK_entry_zero_two : brandtSquaredK 0 2 = -2 := by
  change ((brandtSquaredKZ 0 2 : ℤ) : ℝ) = -2
  exact_mod_cast (show brandtSquaredKZ 0 2 = (-2 : ℤ) by decide)

/-- The Ward constant mode persists: every row of the squared generator sums to zero. -/
theorem brandtSquaredK_rowSum_zero :
    ∀ i, ∑ j, brandtSquaredK i j = 0 := by
  have hZ : ∀ i : Fin 15, ∑ j, brandtSquaredKZ i j = 0 := by decide
  intro i
  change (∑ j, ((brandtSquaredKZ i j : ℤ) : ℝ)) = 0
  exact_mod_cast hZ i

/-- Despite its zero row sums, the squared generator is not off-diagonal nonnegative. -/
theorem brandtSquaredK_not_offDiagonal_nonneg :
    ¬ ∀ i j : Fin 15, i ≠ j → 0 ≤ brandtSquaredK i j := by
  intro h
  have h02 := h 0 2 (by decide)
  rw [brandtSquaredK_entry_zero_two] at h02
  norm_num at h02

private def rawDensityZ : Fin 15 → ℤ :=
  ![1, 100, 1000, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100]

private def rawVelocityZ : Fin 15 → ℤ :=
  ![-1206, 4905, -12501, -801, 0, 0, 0, 0, 0, 5400, -900, 16200, -900, 0, 0]

private theorem brandtSquaredKZ_mulVec_rawDensityZ :
    brandtSquaredKZ *ᵥ rawDensityZ = rawVelocityZ := by
  decide

/-- The unnormalized positive witness: `f 0 = 1/100`, `f 2 = 10`, otherwise `1`. -/
def rawDensity (i : Fin 15) : ℝ :=
  (rawDensityZ i : ℝ) / 100

/-- Every component of the raw witness is positive. -/
theorem rawDensity_pos : ∀ i, 0 < rawDensity i := by
  intro i
  fin_cases i <;> norm_num [rawDensity, rawDensityZ]

/-- The stationary weighted mass of the raw witness. -/
def rawMass : ℝ :=
  RHClose.BrandtGraphEntropy.brandtWeightedMass rawDensity

/-- Exact mass of the raw witness. -/
theorem rawMass_eq : rawMass = 13403 / 8300 := by
  norm_num [rawMass, RHClose.BrandtGraphEntropy.brandtWeightedMass,
    RHClose.BrandtGraphEntropy.brandtPi, rawDensity, rawDensityZ,
    ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR,
    ClassicalRH.BrandtData.eichlerWeights, Fin.sum_univ_succ]

/-- The raw witness normalized by its exact stationary weighted mass. -/
def witnessDensity (i : Fin 15) : ℝ :=
  rawDensity i / rawMass

/-- Every component of the normalized witness is strictly positive. -/
theorem witnessDensity_pos : ∀ i, 0 < witnessDensity i := by
  intro i
  apply div_pos (rawDensity_pos i)
  rw [rawMass_eq]
  norm_num

/-- The normalized witness has stationary weighted mass one. -/
theorem witnessDensity_mass_one :
    RHClose.BrandtGraphEntropy.brandtWeightedMass witnessDensity = 1 := by
  have hm : rawMass ≠ 0 := by
    rw [rawMass_eq]
    norm_num
  unfold RHClose.BrandtGraphEntropy.brandtWeightedMass witnessDensity
  calc
    (∑ i, RHClose.BrandtGraphEntropy.brandtPi i * (rawDensity i / rawMass)) =
        (∑ i, RHClose.BrandtGraphEntropy.brandtPi i * rawDensity i) / rawMass := by
          simp only [div_eq_mul_inv, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = rawMass / rawMass := by rfl
    _ = 1 := div_self hm

/--
The instantaneous reverse-log-barrier rate associated with the candidate
velocity `f' = K f`.
-/
def squaredEntropyRate (f : Fin 15 → ℝ) : ℝ :=
  -(∑ i, RHClose.BrandtGraphEntropy.brandtPi i *
    (brandtSquaredK *ᵥ f) i / f i)

private theorem brandtSquaredK_mulVec_rawDensity :
    brandtSquaredK *ᵥ rawDensity =
      fun i => (rawVelocityZ i : ℝ) / 100 := by
  funext i
  have hZi := congrFun brandtSquaredKZ_mulVec_rawDensityZ i
  change (∑ j, (brandtSquaredKZ i j : ℝ) * ((rawDensityZ j : ℝ) / 100)) =
    (rawVelocityZ i : ℝ) / 100
  calc
    (∑ j, (brandtSquaredKZ i j : ℝ) * ((rawDensityZ j : ℝ) / 100)) =
        (∑ j, (brandtSquaredKZ i j : ℝ) * (rawDensityZ j : ℝ)) / 100 := by
          simp only [div_eq_mul_inv, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = (rawVelocityZ i : ℝ) / 100 := by
      congr 1
      exact_mod_cast hZi

private theorem raw_squaredEntropyRate_eq :
    squaredEntropyRate rawDensity = 1453383 / 41500 := by
  unfold squaredEntropyRate
  rw [brandtSquaredK_mulVec_rawDensity]
  norm_num [rawDensity, rawDensityZ, rawVelocityZ,
    RHClose.BrandtGraphEntropy.brandtPi,
    ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR,
    ClassicalRH.BrandtData.eichlerWeights, Fin.sum_univ_succ]

private theorem brandtSquaredK_mulVec_witnessDensity (i : Fin 15) :
    (brandtSquaredK *ᵥ witnessDensity) i =
      (brandtSquaredK *ᵥ rawDensity) i / rawMass := by
  unfold witnessDensity
  change (∑ j, brandtSquaredK i j * (rawDensity j / rawMass)) =
    (∑ j, brandtSquaredK i j * rawDensity j) / rawMass
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem squaredEntropyRate_witness_eq_raw :
    squaredEntropyRate witnessDensity = squaredEntropyRate rawDensity := by
  have hm : rawMass ≠ 0 := by
    rw [rawMass_eq]
    norm_num
  unfold squaredEntropyRate
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [brandtSquaredK_mulVec_witnessDensity]
  unfold witnessDensity
  have hraw : rawDensity i ≠ 0 := ne_of_gt (rawDensity_pos i)
  field_simp [hm, hraw]

/-- The normalized positive witness has an exactly positive reverse-entropy rate. -/
theorem witness_squaredEntropyRate_eq :
    squaredEntropyRate witnessDensity = 1453383 / 41500 := by
  rw [squaredEntropyRate_witness_eq_raw, raw_squaredEntropyRate_eq]

/--
The naive squared Brandt flow fails universal reverse-entropy dissipativity,
even on a strictly positive density of normalized stationary weighted mass.
-/
theorem witness_squaredEntropyRate_pos :
    0 < squaredEntropyRate witnessDensity := by
  rw [witness_squaredEntropyRate_eq]
  norm_num

end

end RHClose.BrandtSquaredFlowObstruction
