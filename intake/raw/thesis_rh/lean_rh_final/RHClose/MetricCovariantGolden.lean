import Mathlib

/-!
# Metric-covariant octant-to-golden transport

The raw golden companion matrix is symmetric for the Euclidean metric, but it
is not self-adjoint for the `A₂` Gram matrix.  The triangular change of frame
below repairs that mismatch exactly.

Writing

* `G = [[2,-1],[-1,2]]`,
* `M = [[0,-1],[-1,-1]]`, and
* `L = [[1,-1/2],[0,sqrt(3)/2]]`,

we have `2 LᵀL = G`.  The explicitly transported operator `A` satisfies
`L A = M L`, the golden equation `A² + A - I = 0`, and the metric-adjoint
identity `AᵀG = GA`.  Thus the apparent failure of the raw matrix `M` is a
coordinate mismatch, not a failure of the golden operator.

The final lemmas show that every affine shell `aI+bA` retains metric
self-adjointness, that any two such shells commute, and that `L` intertwines
them with the corresponding Euclidean golden shells `aI+bM`.
-/

namespace RHClose.MetricCovariantGolden

noncomputable section

open Matrix

/-- The `A₂` metric carried by the two-dimensional octant plane. -/
def octantGram : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2, -1; -1, 2]

/-- A symmetric companion realization of the golden polynomial
`X² + X - 1`. -/
def goldenOperator : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1; -1, -1]

/-- Triangular passage from the `A₂` metric frame to an orthonormal golden
frame, up to the overall factor `2`. -/
def octantToGolden : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, -(1 / 2); 0, Real.sqrt 3 / 2]

/-- The golden operator transported back to the `A₂` frame.  This is the
explicit form of `L⁻¹ M L`; the intertwining theorem below is the inverse-free
statement of that conjugacy. -/
def covariantGoldenOperator : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-Real.sqrt 3 / 3, -(1 / 2) - Real.sqrt 3 / 3;
     -(2 * Real.sqrt 3 / 3), Real.sqrt 3 / 3 - 1]

/-- Self-adjointness relative to a Gram matrix `G`: `TᵀG = GT`. -/
def IsGramSelfAdjoint
    (G T : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  T.transpose * G = G * T

private theorem sqrt_three_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := by
  exact Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-- The triangular frame has exactly the `A₂` Gram matrix. -/
theorem two_mul_transpose_mul_octantToGolden :
    2 • (octantToGolden.transpose * octantToGolden) = octantGram := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [octantToGolden, octantGram, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals nlinarith [sqrt_three_sq]

/-- Exact inverse-free conjugacy: the covariant operator becomes the symmetric
golden companion matrix after applying the frame map. -/
theorem octantToGolden_mul_covariantGoldenOperator :
    octantToGolden * covariantGoldenOperator =
      goldenOperator * octantToGolden := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [octantToGolden, covariantGoldenOperator, goldenOperator,
      Matrix.mul_apply, Fin.sum_univ_two]
  all_goals nlinarith [sqrt_three_sq]

/-- The transported operator satisfies the golden polynomial exactly. -/
theorem covariantGoldenOperator_golden_polynomial :
    covariantGoldenOperator * covariantGoldenOperator +
        covariantGoldenOperator - 1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [covariantGoldenOperator]
  all_goals nlinarith [sqrt_three_sq]

/-- The transported operator is self-adjoint for the `A₂` metric. -/
theorem covariantGoldenOperator_isGramSelfAdjoint :
    IsGramSelfAdjoint octantGram covariantGoldenOperator := by
  unfold IsGramSelfAdjoint
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [covariantGoldenOperator, octantGram, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

/-- The raw Euclidean golden matrix is not self-adjoint for the untransported
`A₂` metric. -/
theorem goldenOperator_not_isGramSelfAdjoint :
    ¬ IsGramSelfAdjoint octantGram goldenOperator := by
  intro h
  have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 0 1) h
  norm_num [IsGramSelfAdjoint, goldenOperator, octantGram, Matrix.mul_apply,
    Fin.sum_univ_two] at h01

/-- An affine shell in the metric-covariant golden operator. -/
def covariantShell (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • covariantGoldenOperator

/-- The corresponding affine shell in the Euclidean golden frame. -/
def goldenShell (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • goldenOperator

/-- Every affine shell remains self-adjoint for the `A₂` metric. -/
theorem covariantShell_isGramSelfAdjoint (a b : ℝ) :
    IsGramSelfAdjoint octantGram (covariantShell a b) := by
  unfold IsGramSelfAdjoint
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [covariantShell, covariantGoldenOperator, octantGram,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Any two affine shells in the same golden generator commute. -/
theorem covariantShell_commute (a b c d : ℝ) :
    covariantShell a b * covariantShell c d =
      covariantShell c d * covariantShell a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [covariantShell, covariantGoldenOperator, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

/-- The same frame map intertwines every affine shell, not only its golden
generator. -/
theorem octantToGolden_intertwines_shell (a b : ℝ) :
    octantToGolden * covariantShell a b =
      goldenShell a b * octantToGolden := by
  unfold covariantShell goldenShell
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    octantToGolden_mul_covariantGoldenOperator]

/-- A weighted finite sum of covariant golden shells is again the shell whose
two affine coefficients are the corresponding weighted sums. -/
theorem sum_smul_covariantShell {ι : Type*} (s : Finset ι)
    (w a b : ι → ℝ) :
    (∑ i ∈ s, w i • covariantShell (a i) (b i)) =
      covariantShell (∑ i ∈ s, w i * a i) (∑ i ∈ s, w i * b i) := by
  simp [covariantShell, smul_add, smul_smul, Finset.sum_add_distrib]
  rw [← Finset.sum_smul, ← Finset.sum_smul]

/-- A covariant golden shell can be scalar only when its golden-generator
coefficient vanishes.  This is the algebraic criterion consumed by the
all-tooth flatness receipt. -/
theorem covariantShell_eq_scalar_imp_goldenCoefficient_eq_zero
    {a b c : ℝ}
    (h : covariantShell a b = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    b = 0 := by
  have h10 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 1 0) h
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  simp [covariantShell, covariantGoldenOperator] at h10
  nlinarith

#print axioms two_mul_transpose_mul_octantToGolden
#print axioms octantToGolden_mul_covariantGoldenOperator
#print axioms covariantGoldenOperator_golden_polynomial
#print axioms covariantGoldenOperator_isGramSelfAdjoint
#print axioms goldenOperator_not_isGramSelfAdjoint
#print axioms covariantShell_isGramSelfAdjoint
#print axioms covariantShell_commute
#print axioms octantToGolden_intertwines_shell
#print axioms sum_smul_covariantShell
#print axioms covariantShell_eq_scalar_imp_goldenCoefficient_eq_zero

end

end RHClose.MetricCovariantGolden
