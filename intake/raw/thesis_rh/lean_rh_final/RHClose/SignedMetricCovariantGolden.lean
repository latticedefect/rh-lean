import RHClose.MetricCovariantGolden

/-!
# Signed metric-covariant golden shells

`MetricCovariantGolden` treats the level-167 branch, whose golden generator
has characteristic polynomial `X^2 + X - 1`.  The measured strict-golden
tower also contains the opposite trace branch `X^2 - X - 1`.  This file
shows that no new metric frame is required for that sign change.

If `t^2 = 1`, multiply the level-167 generator by `-t`.  The resulting
operator has polynomial `X^2 - t X - 1`, remains self-adjoint for the same
`A2` Gram matrix, and is still intertwined by the same triangular frame.
Every affine Hecke shell in that signed generator inherits self-adjointness,
pairwise commutativity, and the same intertwining identity.

These are level-uniform algebraic statements.  They do not construct a
cofinal arithmetic family, prove that an actual Brandt restriction is affine
in the signed generator, or supply the level-dependent embedding into the
Brandt module.
-/

namespace RHClose.SignedMetricCovariantGolden

noncomputable section

open Matrix
open RHClose.MetricCovariantGolden

private theorem sqrt_three_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := by
  exact Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-- The trace-`t` source generator.  For `t = -1` this is the existing
level-167 generator; for `t = 1` it is its negative. -/
def signedCovariantGoldenOperator (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-t) • covariantGoldenOperator

/-- The corresponding trace-`t` generator in the Euclidean golden frame. -/
def signedGoldenOperator (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-t) • goldenOperator

/-- Both strict-golden trace branches satisfy `X^2 - tX - 1`. -/
theorem signedCovariantGoldenOperator_polynomial {t : ℝ} (ht : t ^ 2 = 1) :
    signedCovariantGoldenOperator t * signedCovariantGoldenOperator t -
        t • signedCovariantGoldenOperator t - 1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [signedCovariantGoldenOperator, covariantGoldenOperator] <;>
    nlinarith [sqrt_three_sq]

/-- The sign change preserves self-adjointness for the octant metric. -/
theorem signedCovariantGoldenOperator_isGramSelfAdjoint (t : ℝ) :
    IsGramSelfAdjoint octantGram (signedCovariantGoldenOperator t) := by
  unfold IsGramSelfAdjoint signedCovariantGoldenOperator
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    covariantGoldenOperator_isGramSelfAdjoint]

/-- The same triangular frame intertwines either strict-golden trace branch. -/
theorem octantToGolden_intertwines_signedGenerator (t : ℝ) :
    octantToGolden * signedCovariantGoldenOperator t =
      signedGoldenOperator t * octantToGolden := by
  unfold signedCovariantGoldenOperator signedGoldenOperator
  rw [Matrix.mul_smul, Matrix.smul_mul,
    octantToGolden_mul_covariantGoldenOperator]

/-- An arbitrary Hecke shell in the trace-`t` quadratic field. -/
def signedCovariantShell (t a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  a • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    b • signedCovariantGoldenOperator t

/-- The same shell in the Euclidean golden frame. -/
def signedGoldenShell (t a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • signedGoldenOperator t

/-- Every affine shell on either sign branch is octant-metric self-adjoint. -/
theorem signedCovariantShell_isGramSelfAdjoint (t a b : ℝ) :
    IsGramSelfAdjoint octantGram (signedCovariantShell t a b) := by
  unfold IsGramSelfAdjoint
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [signedCovariantShell, signedCovariantGoldenOperator,
      covariantGoldenOperator, octantGram, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

/-- Shells on one signed quadratic factor commute for all indices. -/
theorem signedCovariantShell_commute (t a b c d : ℝ) :
    signedCovariantShell t a b * signedCovariantShell t c d =
      signedCovariantShell t c d * signedCovariantShell t a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [signedCovariantShell, signedCovariantGoldenOperator,
      covariantGoldenOperator, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- One fixed frame intertwines every affine shell on either sign branch. -/
theorem octantToGolden_intertwines_signedShell (t a b : ℝ) :
    octantToGolden * signedCovariantShell t a b =
      signedGoldenShell t a b * octantToGolden := by
  unfold signedCovariantShell signedGoldenShell
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    octantToGolden_intertwines_signedGenerator]

/-! ## Recovering shell coefficients from two conjugate eigenvalue waves -/

/-- Slope of the unique affine polynomial taking `rootA, rootB` to
`valueA, valueB`. -/
def affineSlope (rootA rootB valueA valueB : ℝ) : ℝ :=
  (valueA - valueB) / (rootA - rootB)

/-- Constant coefficient of that affine polynomial. -/
def affineIntercept (rootA rootB valueA valueB : ℝ) : ℝ :=
  valueA - affineSlope rootA rootB valueA valueB * rootA

theorem affine_reconstruct_left {rootA rootB valueA valueB : ℝ}
    (_ : rootA ≠ rootB) :
    affineIntercept rootA rootB valueA valueB +
        affineSlope rootA rootB valueA valueB * rootA = valueA := by
  simp [affineIntercept]

theorem affine_reconstruct_right {rootA rootB valueA valueB : ℝ}
    (hroots : rootA ≠ rootB) :
    affineIntercept rootA rootB valueA valueB +
        affineSlope rootA rootB valueA valueB * rootB = valueB := by
  have hden : rootA - rootB ≠ 0 := sub_ne_zero.mpr hroots
  simp only [affineIntercept, affineSlope]
  field_simp [hden]
  ring

/-- The two scalar eigenvalue waves already determine the affine shell
coefficients uniquely.  What they do not determine is an embedding of this
abstract two-dimensional shell into the actual Brandt module. -/
theorem affine_coefficients_unique {rootA rootB valueA valueB a b : ℝ}
    (hroots : rootA ≠ rootB)
    (hA : a + b * rootA = valueA) (hB : a + b * rootB = valueB) :
    a = affineIntercept rootA rootB valueA valueB ∧
      b = affineSlope rootA rootB valueA valueB := by
  have hden : rootA - rootB ≠ 0 := sub_ne_zero.mpr hroots
  have hbmul : b * (rootA - rootB) = valueA - valueB := by
    nlinarith [hA, hB]
  have hb : b = affineSlope rootA rootB valueA valueB := by
    rw [affineSlope]
    exact (eq_div_iff hden).2 hbmul
  constructor
  · rw [affineIntercept, ← hb]
    nlinarith [hA]
  · exact hb

/-! ## A genuinely level-indexed shell family

The family below isolates the exact arithmetic datum still required from the
Brandt tower: two scalar coefficients for every level and every shell.  Once
those coefficients are supplied, all metric and covariance conclusions hold
simultaneously at every level, regardless of how the signs alternate.
-/

/-- Level-indexed affine golden-shell data.  This is the algebraic output one
would obtain after proving that every actual two-dimensional Hecke restriction
lies in the quadratic algebra generated by `T_2`. -/
structure SignedGoldenShellFamily (Level : Type*) where
  traceSign : Level → ℝ
  traceSign_sq : ∀ P, traceSign P ^ 2 = 1
  coeffI : Level → ℕ → ℝ
  coeffGolden : Level → ℕ → ℝ

def SignedGoldenShellFamily.sourceAction {Level : Type*}
    (F : SignedGoldenShellFamily Level) (P : Level) (n : ℕ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  signedCovariantShell (F.traceSign P) (F.coeffI P n) (F.coeffGolden P n)

def SignedGoldenShellFamily.targetAction {Level : Type*}
    (F : SignedGoldenShellFamily Level) (P : Level) (n : ℕ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  signedGoldenShell (F.traceSign P) (F.coeffI P n) (F.coeffGolden P n)

theorem SignedGoldenShellFamily.sourceAction_isGramSelfAdjoint
    {Level : Type*} (F : SignedGoldenShellFamily Level) (P : Level) (n : ℕ) :
    IsGramSelfAdjoint octantGram (F.sourceAction P n) :=
  signedCovariantShell_isGramSelfAdjoint _ _ _

theorem SignedGoldenShellFamily.sourceActions_commute
    {Level : Type*} (F : SignedGoldenShellFamily Level) (P : Level) (m n : ℕ) :
    F.sourceAction P m * F.sourceAction P n =
      F.sourceAction P n * F.sourceAction P m :=
  signedCovariantShell_commute _ _ _ _ _

theorem SignedGoldenShellFamily.frame_intertwines
    {Level : Type*} (F : SignedGoldenShellFamily Level) (P : Level) (n : ℕ) :
    octantToGolden * F.sourceAction P n =
      F.targetAction P n * octantToGolden :=
  octantToGolden_intertwines_signedShell _ _ _

#print axioms signedCovariantGoldenOperator_polynomial
#print axioms signedCovariantGoldenOperator_isGramSelfAdjoint
#print axioms octantToGolden_intertwines_signedGenerator
#print axioms signedCovariantShell_isGramSelfAdjoint
#print axioms signedCovariantShell_commute
#print axioms octantToGolden_intertwines_signedShell
#print axioms affine_reconstruct_left
#print axioms affine_reconstruct_right
#print axioms affine_coefficients_unique
#print axioms SignedGoldenShellFamily.sourceAction_isGramSelfAdjoint
#print axioms SignedGoldenShellFamily.sourceActions_commute
#print axioms SignedGoldenShellFamily.frame_intertwines

end

end RHClose.SignedMetricCovariantGolden
