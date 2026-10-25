import RHClose.FrickeOddGoldenTransport167

/-!
# PentagonalGoldenShell -- a literal pentagon carries the Brandt golden block

The adjacency of the five-cycle has characteristic polynomial

`(X - 2) * (X^2 + X - 1)^2`.

This file isolates one rational two-dimensional copy of the golden factor.
Its basis consists of two vertex differences, has Euclidean Gram `2 I`, and
intertwines the pentagon adjacency with the same symmetric golden companion
matrix used by the level-167 Brandt packet.  Composing the pentagon coordinate
map with the concrete Brandt inclusion gives an exact rank-two
pentagon-to-Brandt operator intertwiner.  The uniform pentagon photon is killed.

These are finite algebraic identities.  They identify the local pentagonal
frustration mode with the existing golden packet at level 167; they do not
construct the Kerr origin of the pentagon, a cofinal family of such shells, or
the finite-to-Polya limit.
-/

namespace RHClose.PentagonalGoldenShell

open Matrix
open RHClose.HeckeLOperator
open RHClose.MetricCovariantGolden
open RHClose.FaceBrandtMetric167

noncomputable section

/-- Adjacency matrix of the cycle `0-1-2-3-4-0`. -/
def pentagonAdjacency : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 1, 0, 0, 1;
     1, 0, 1, 0, 0;
     0, 1, 0, 1, 0;
     0, 0, 1, 0, 1;
     1, 0, 0, 1, 0]

/-- One rational golden copy in the pentagon: the columns are
`e_1-e_4` and `e_3-e_2`. -/
def pentagonGoldenBasis : Matrix (Fin 5) (Fin 2) ℝ :=
  ![![0, 0], ![1, 0], ![0, -1], ![0, 1], ![-1, 0]]

/-- The normalized coordinate map on the selected golden copy. -/
def pentagonGoldenLeftInverse : Matrix (Fin 2) (Fin 5) ℝ :=
  (1 / 2 : ℝ) • pentagonGoldenBasis.transpose

/-- The uniform real mode on the five pentagon vertices. -/
def pentagonPhoton : Fin 5 → ℝ := fun _ => 1

/-- The selected pentagon plane has the same `2 I` metric as the concrete
level-167 Brandt golden basis. -/
theorem pentagonGoldenBasis_gram :
    pentagonGoldenBasis.transpose * pentagonGoldenBasis =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pentagonGoldenBasis, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The normalized coordinate map is a left inverse. -/
theorem pentagonGoldenLeftInverse_mul_basis :
    pentagonGoldenLeftInverse * pentagonGoldenBasis =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [pentagonGoldenLeftInverse, Matrix.smul_mul,
    pentagonGoldenBasis_gram]
  simp [smul_smul]

/-- The literal pentagon adjacency acts on the selected plane by the same
golden companion matrix as `B_2(167)`. -/
theorem pentagonGoldenBasis_intertwines :
    pentagonAdjacency * pentagonGoldenBasis =
      pentagonGoldenBasis * goldenOperator := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pentagonAdjacency, pentagonGoldenBasis, goldenOperator,
      Matrix.mul_apply, Fin.sum_univ_succ]

/-- The coordinate map intertwines in the reverse direction. -/
theorem pentagonGoldenLeftInverse_intertwines :
    pentagonGoldenLeftInverse * pentagonAdjacency =
      goldenOperator * pentagonGoldenLeftInverse := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pentagonGoldenLeftInverse, pentagonAdjacency,
      pentagonGoldenBasis, goldenOperator, Matrix.mul_apply,
      Fin.sum_univ_succ]

/-- The exact rank-two map from the five pentagon vertices to the fifteen
Brandt coordinates. -/
def pentagonToBrandt167 : Matrix (Fin 15) (Fin 5) ℝ :=
  brandtGoldenBasis167 * pentagonGoldenLeftInverse

/-- On the selected golden plane, the pentagon-to-Brandt map is exactly the
existing concrete Brandt inclusion. -/
theorem pentagonToBrandt167_mul_goldenBasis :
    pentagonToBrandt167 * pentagonGoldenBasis = brandtGoldenBasis167 := by
  rw [pentagonToBrandt167, Matrix.mul_assoc,
    pentagonGoldenLeftInverse_mul_basis, Matrix.mul_one]

/-- **Pentagonal shell to Brandt packet.** The literal five-cycle adjacency
intertwines exactly with the actual level-167 Brandt operator on the selected
golden channel. -/
theorem pentagonToBrandt167_intertwines :
    ClassicalRH.Confluence.EichlerMetric.B167R * pentagonToBrandt167 =
      pentagonToBrandt167 * pentagonAdjacency := by
  unfold pentagonToBrandt167
  calc
    ClassicalRH.Confluence.EichlerMetric.B167R *
        (brandtGoldenBasis167 * pentagonGoldenLeftInverse) =
      (ClassicalRH.Confluence.EichlerMetric.B167R *
        brandtGoldenBasis167) * pentagonGoldenLeftInverse := by
          rw [Matrix.mul_assoc]
    _ = (brandtGoldenBasis167 * goldenOperator) *
        pentagonGoldenLeftInverse := by
          rw [brandtGoldenBasis167_intertwines]
    _ = brandtGoldenBasis167 *
        (goldenOperator * pentagonGoldenLeftInverse) := by
          rw [Matrix.mul_assoc]
    _ = brandtGoldenBasis167 *
        (pentagonGoldenLeftInverse * pentagonAdjacency) := by
          rw [pentagonGoldenLeftInverse_intertwines]
    _ = (brandtGoldenBasis167 * pentagonGoldenLeftInverse) *
        pentagonAdjacency := by
          rw [Matrix.mul_assoc]

/-- The uniform pentagon mode is not part of the frustrated golden channel. -/
theorem pentagonGoldenLeftInverse_photon :
    pentagonGoldenLeftInverse *ᵥ pentagonPhoton = 0 := by
  funext i
  fin_cases i <;>
    norm_num [pentagonGoldenLeftInverse, pentagonGoldenBasis, pentagonPhoton,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- Consequently the pentagon-to-Brandt map kills the uniform pentagon photon. -/
theorem pentagonToBrandt167_photon :
    pentagonToBrandt167 *ᵥ pentagonPhoton = 0 := by
  rw [pentagonToBrandt167, ← Matrix.mulVec_mulVec,
    pentagonGoldenLeftInverse_photon, Matrix.mulVec_zero]

#print axioms pentagonGoldenBasis_gram
#print axioms pentagonGoldenLeftInverse_mul_basis
#print axioms pentagonGoldenBasis_intertwines
#print axioms pentagonGoldenLeftInverse_intertwines
#print axioms pentagonToBrandt167_mul_goldenBasis
#print axioms pentagonToBrandt167_intertwines
#print axioms pentagonGoldenLeftInverse_photon
#print axioms pentagonToBrandt167_photon

end

end RHClose.PentagonalGoldenShell
