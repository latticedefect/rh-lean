import RHClose.GoldenEnergyAdapter
import RHClose.GoldenDiagonalPencil
import Mathlib.Tactic.Ring

/-!
# Canonical Gram matrices for the existing Hecke energy and Eichler norm

The matrices below are defined from the existing tower and its weights.
Their quadratic-form identities are finite sum identities, not new transport
assumptions.  Each through-level weighted tooth is positive semidefinite and
therefore has a canonical square-root source whose Euclidean norm square is
the exact Hecke energy.  Pullback along a block embedding also supplies the
matrices consumed by GoldenEnergyAdapter.
-/

namespace RHClose.HeckeEnergyGram

noncomputable section

open Matrix
open scoped BigOperators MatrixOrder
open RHClose.InvoluteQToP RHClose.GoldenDiagonalPencil

variable {H p : ℕ} {hp : 0 < H}

/-- The actual reciprocal Eichler metric. -/
def normGram {S : InvolutedHeckeTower H p} (M : HeckeEichlerMetric S) :
    Matrix (Fin H) (Fin H) ℝ :=
  diagonal (fun i => 1 / M.weight i)

theorem normGram_quadratic {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) (v : Fin H → ℝ) :
    v ⬝ᵥ normGram M *ᵥ v = eichlerNormSq M v := by
  simp only [normGram, eichlerNormSq, dotProduct, mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The metric matrix of one through-level Hecke Laplacian. -/
def laplacianGram (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (n : ℕ) :
    Matrix (Fin H) (Fin H) ℝ :=
  wavePhotonEigenvalue p n • normGram M -
    normGram M * (S.toHeckeTower.T n).map (Int.cast : ℤ → ℝ)

theorem laplacianGram_quadratic (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (v : Fin H → ℝ) (n : ℕ) :
    v ⬝ᵥ laplacianGram S M n *ᵥ v = waveLaplacianQuadratic S M v n := by
  rw [laplacianGram, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    normGram_quadratic]
  simp only [smul_eq_mul, eichlerNormSq, waveLaplacianQuadratic]
  congr 1
  simp only [dotProduct, mulVec, Finset.mul_sum, normGram, Matrix.diagonal_mul,
    Matrix.map_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The reciprocal Eichler relation makes the matrix of every through-level
Hecke Laplacian Hermitian.  This is the matrix form of weighted
self-adjointness; no eigenvalue bound is used. -/
theorem laplacianGram_isHermitian (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (n : ℕ) :
    (laplacianGram S M n).IsHermitian := by
  have hnorm : (normGram M).transpose = normGram M := by
    ext i j
    by_cases hij : i = j
    · simp [normGram, hij]
    · simp [normGram, hij, Ne.symm hij]
  have hhecke :
      (normGram M * (S.toHeckeTower.T n).map (Int.cast : ℤ → ℝ)).transpose =
        normGram M * (S.toHeckeTower.T n).map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp only [Matrix.transpose_apply, normGram, Matrix.diagonal_mul,
      Matrix.map_apply]
    rw [one_div_mul_eq_div, one_div_mul_eq_div]
    rw [div_eq_div_iff (M.weight_pos j).ne' (M.weight_pos i).ne']
    exact (M.eichler n i j).symm
  show (laplacianGram S M n)ᴴ = laplacianGram S M n
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  unfold laplacianGram
  rw [Matrix.transpose_sub, Matrix.transpose_smul, hnorm, hhecke]

/-- Every arithmetic tooth through the level has a positive-semidefinite
Laplacian Gram matrix.  This packages the already-proved Ward positivity in
the form required by the canonical matrix square root. -/
theorem laplacianGram_posSemidef (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) {n : ℕ} (hn : 0 < n) (hnp : n ≤ p) :
    (laplacianGram S M n).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (laplacianGram_isHermitian S M n) fun v => ?_
  rw [star_trivial, laplacianGram_quadratic]
  exact waveLaplacianQuadratic_nonneg_through_level S M v hn hnp

/-- The full weighted Gram matrix of one arithmetic tooth, including the
exact von-Mangoldt-over-square-root coefficient used by the Pólya carrier. -/
def weightedToothGram (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (n : ℕ) :
    Matrix (Fin H) (Fin H) ℝ :=
  vonMangoldtSqrtCoefficient n • laplacianGram S M n

/-- Quadratic form represented by the full weighted tooth Gram matrix. -/
theorem weightedToothGram_quadratic (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (v : Fin H → ℝ) (n : ℕ) :
    v ⬝ᵥ weightedToothGram S M n *ᵥ v =
      vonMangoldtSqrtCoefficient n *
        waveLaplacianQuadratic S M v n := by
  unfold weightedToothGram
  rw [Matrix.smul_mulVec, dotProduct_smul, laplacianGram_quadratic]
  rfl

/-- Every weighted prime-power tooth through the level is positive
semidefinite. -/
theorem weightedToothGram_posSemidef (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) {n : ℕ} (hn : 0 < n) (hnp : n ≤ p) :
    (weightedToothGram S M n).PosSemidef :=
  (laplacianGram_posSemidef S M hn hnp).smul
    (vonMangoldtSqrtCoefficient_nonneg n)

/-- Canonical linear square-root source for one prime-power tooth.  This is
defined for every index; the through-level hypotheses are used only when
proving its norm identity. -/
noncomputable def canonicalToothSource (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (n : ℕ) :
    (Fin H → ℝ) →ₗ[ℝ] (Fin H → ℝ) :=
  (CFC.sqrt (weightedToothGram S M n)).mulVecLin

@[simp]
theorem canonicalToothSource_apply (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (n : ℕ) (v : Fin H → ℝ) :
    canonicalToothSource S M n v =
      CFC.sqrt (weightedToothGram S M n) *ᵥ v :=
  rfl

/-- Exact all-prime-power source factorization.  The Euclidean norm square of
the canonical source is the actual weighted Hecke tooth energy, with no
degeneracy-map hypothesis and no Deligne/Ramanujan input. -/
theorem sum_sq_canonicalToothSource_eq_weighted_energy
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (v : Fin H → ℝ) {n : ℕ} (hn : 0 < n) (hnp : n ≤ p) :
    (∑ i, (canonicalToothSource S M n v i) ^ 2) =
      vonMangoldtSqrtCoefficient n *
        waveLaplacianQuadratic S M v n := by
  let G := weightedToothGram S M n
  have hG : G.PosSemidef := weightedToothGram_posSemidef S M hn hnp
  calc
    (∑ i, (canonicalToothSource S M n v i) ^ 2) =
        (CFC.sqrt G *ᵥ v) ⬝ᵥ (CFC.sqrt G *ᵥ v) := by
          simp only [canonicalToothSource_apply, dotProduct]
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = v ⬝ᵥ ((CFC.sqrt G).transpose * CFC.sqrt G) *ᵥ v := by
      simpa using
        (GoldenEnergyAdapter.quadratic_pullback
          (1 : Matrix (Fin H) (Fin H) ℝ) (CFC.sqrt G) v)
    _ = v ⬝ᵥ G *ᵥ v := by
      rw [GoldenEnergyAdapter.sqrt_transpose_mul_self G hG]
    _ = vonMangoldtSqrtCoefficient n *
        waveLaplacianQuadratic S M v n := by
      unfold G weightedToothGram
      rw [Matrix.smul_mulVec, dotProduct_smul, laplacianGram_quadratic]
      rfl

/-- The actual linear von-Mangoldt carrier, with literal cutoff n <= p. -/
def energyGram (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) :
    Matrix (Fin H) (Fin H) ℝ :=
  ∑ n ∈ Finset.Icc 1 p, vonMangoldtSqrtCoefficient n • laplacianGram S M n

theorem energyGram_quadratic (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (v : Fin H → ℝ) :
    v ⬝ᵥ energyGram S M *ᵥ v = primePowerWaveEnergy S M v := by
  have hsum : ∀ t : Finset ℕ,
      v ⬝ᵥ (∑ n ∈ t, vonMangoldtSqrtCoefficient n • laplacianGram S M n) *ᵥ v =
        ∑ n ∈ t, vonMangoldtSqrtCoefficient n * waveLaplacianQuadratic S M v n := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha, add_mulVec, dotProduct_add, smul_mulVec,
        dotProduct_smul, smul_eq_mul, ih, laplacianGram_quadratic]
  exact hsum (Finset.Icc 1 p)

/-- Norm representation for an arbitrary rectangular block embedding. -/
theorem embedded_norm {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) {d : ℕ}
    (J : Matrix (Fin H) (Fin d) ℝ) (u : Fin d → ℝ) :
    eichlerNormSq M (J *ᵥ u) =
      u ⬝ᵥ (J.transpose * normGram M * J) *ᵥ u := by
  rw [← normGram_quadratic, GoldenEnergyAdapter.quadratic_pullback]

/-- Energy representation for an arbitrary rectangular block embedding. -/
theorem embedded_energy (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) {d : ℕ}
    (J : Matrix (Fin H) (Fin d) ℝ) (u : Fin d → ℝ) :
    primePowerWaveEnergy S M (J *ᵥ u) =
      u ⬝ᵥ (J.transpose * energyGram S M * J) *ᵥ u := by
  rw [← energyGram_quadratic, GoldenEnergyAdapter.quadratic_pullback]

#print axioms energyGram_quadratic
#print axioms laplacianGram_isHermitian
#print axioms laplacianGram_posSemidef
#print axioms weightedToothGram_quadratic
#print axioms weightedToothGram_posSemidef
#print axioms canonicalToothSource_apply
#print axioms sum_sq_canonicalToothSource_eq_weighted_energy
#print axioms embedded_energy
#print axioms embedded_norm

end

end RHClose.HeckeEnergyGram
