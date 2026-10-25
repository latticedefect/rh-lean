import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# GlobalPeterssonLift -- quadratic Hecke orthogonality with window-valued teeth

The level-aspect carrier must be quadratic before the automorphic average is
taken.  A scalar first trace forgets the translated window vectors.  By
contrast, the Petersson Gram of the Hecke coefficients acts on the complete
finite family of Hilbert-valued tooth vectors.

This file proves the finite algebra behind that observation.  For coefficients
`heckeCoeff psi n`, harmonic weights `weight psi`, and window/tooth vectors
`v n`, the weighted squared norm of

`sum n in support, heckeCoeff psi n * v n`

is exactly the double contraction of the Petersson Gram with the Hilbert Gram
of the vectors.  If the Petersson Gram is the Kronecker delta on the finite
support, the result is the full sum of tooth energies, with no flat-profile or
one-scalar-per-level hypothesis.

The classical Petersson trace formula supplies a delta plus an explicit
Kloosterman--Bessel error.  That arithmetic theorem and an error estimate for
the moving support `n <= P` are not asserted here.  Nor does diagonal recovery
by itself prove the sharp Pólya `1/8` lower bound.
-/

namespace RHClose.GlobalPeterssonLift

open scoped BigOperators RealInnerProductSpace

noncomputable section

variable {Form Tooth E : Type*}
  [Fintype Form] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Harmonic/Petersson Gram of the Hecke coefficient columns. -/
def peterssonGram (weight : Form → ℝ) (heckeCoeff : Form → Tooth → ℝ)
    (m n : Tooth) : ℝ :=
  ∑ psi, weight psi * heckeCoeff psi m * heckeCoeff psi n

/-- The full window-valued Hecke synthesis on a finite arithmetic support. -/
def spectralSynthesis (heckeCoeff : Form → Tooth → ℝ)
    (v : Tooth → E) (support : Finset Tooth) (psi : Form) : E :=
  ∑ n ∈ support, heckeCoeff psi n • v n

/-- Harmonic average of the squared synthesis norms. -/
def harmonicSynthesisEnergy (weight : Form → ℝ)
    (heckeCoeff : Form → Tooth → ℝ) (v : Tooth → E)
    (support : Finset Tooth) : ℝ :=
  ∑ psi, weight psi * ‖spectralSynthesis heckeCoeff v support psi‖ ^ 2

/-- Nonnegative harmonic weights make every finite Petersson synthesis energy
manifestly nonnegative. -/
theorem harmonicSynthesisEnergy_nonneg
    (weight : Form → ℝ) (heckeCoeff : Form → Tooth → ℝ)
    (v : Tooth → E) (support : Finset Tooth)
    (hweight : ∀ psi, 0 ≤ weight psi) :
    0 ≤ harmonicSynthesisEnergy weight heckeCoeff v support := by
  unfold harmonicSynthesisEnergy
  exact Finset.sum_nonneg fun psi _ => mul_nonneg (hweight psi) (sq_nonneg _)

/-- **Vector-valued Petersson expansion.**  The automorphic quadratic average
retains every cross-tooth covariance `⟪v m, v n⟫`; taking a first trace would
discard precisely this information. -/
theorem harmonicSynthesisEnergy_eq_gram_contraction
    (weight : Form → ℝ) (heckeCoeff : Form → Tooth → ℝ)
    (v : Tooth → E) (support : Finset Tooth) :
    harmonicSynthesisEnergy weight heckeCoeff v support =
      ∑ m ∈ support, ∑ n ∈ support,
        peterssonGram weight heckeCoeff m n * ⟪v m, v n⟫ := by
  classical
  unfold harmonicSynthesisEnergy spectralSynthesis peterssonGram
  simp_rw [← real_inner_self_eq_norm_sq]
  simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro psi hpsi
  ring

/-- Exact orthogonality on the retained arithmetic support recovers the sum of
all Hilbert-valued tooth energies. -/
theorem harmonicSynthesisEnergy_eq_sum_normSq_of_delta
    [DecidableEq Tooth]
    (weight : Form → ℝ) (heckeCoeff : Form → Tooth → ℝ)
    (v : Tooth → E) (support : Finset Tooth)
    (hdelta : ∀ m ∈ support, ∀ n ∈ support,
      peterssonGram weight heckeCoeff m n = if m = n then 1 else 0) :
    harmonicSynthesisEnergy weight heckeCoeff v support =
      ∑ n ∈ support, ‖v n‖ ^ 2 := by
  classical
  rw [harmonicSynthesisEnergy_eq_gram_contraction]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.sum_eq_single m]
  · rw [hdelta m hm m hm, if_pos rfl, one_mul, real_inner_self_eq_norm_sq]
  · intro n hn hnm
    rw [hdelta m hm n hn, if_neg (Ne.symm hnm), zero_mul]
  · exact fun hnot => (hnot hm).elim

/-- Delta plus an explicit arithmetic error gives the exact diagonal tooth
energy plus the corresponding covariance error.  In the classical trace
formula `error m n` is the Kloosterman--Bessel term. -/
theorem harmonicSynthesisEnergy_eq_sum_normSq_add_error
    [DecidableEq Tooth]
    (weight : Form → ℝ) (heckeCoeff : Form → Tooth → ℝ)
    (v : Tooth → E) (support : Finset Tooth) (error : Tooth → Tooth → ℝ)
    (htrace : ∀ m ∈ support, ∀ n ∈ support,
      peterssonGram weight heckeCoeff m n =
        (if m = n then 1 else 0) + error m n) :
    harmonicSynthesisEnergy weight heckeCoeff v support =
      (∑ n ∈ support, ‖v n‖ ^ 2) +
        ∑ m ∈ support, ∑ n ∈ support, error m n * ⟪v m, v n⟫ := by
  classical
  rw [harmonicSynthesisEnergy_eq_gram_contraction]
  have hexpand :
      (∑ m ∈ support, ∑ n ∈ support,
        peterssonGram weight heckeCoeff m n * ⟪v m, v n⟫) =
      ∑ m ∈ support, ∑ n ∈ support,
        ((if m = n then 1 else 0) + error m n) * ⟪v m, v n⟫ := by
    apply Finset.sum_congr rfl
    intro m hm
    apply Finset.sum_congr rfl
    intro n hn
    rw [htrace m hm n hn]
  rw [hexpand]
  simp_rw [add_mul, Finset.sum_add_distrib]
  have hdiag :
      (∑ m ∈ support, ∑ n ∈ support,
        (if m = n then 1 else 0) * ⟪v m, v n⟫) =
        ∑ m ∈ support, ‖v m‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.sum_eq_single m]
    · rw [if_pos rfl, one_mul, real_inner_self_eq_norm_sq]
    · intro n hn hnm
      rw [if_neg (Ne.symm hnm), zero_mul]
    · exact fun hnot => (hnot hm).elim
  rw [hdiag]

/-- A direct majorant for the covariance error.  This is the exact analytic
quantity that a level-aspect Kloosterman--Bessel estimate must drive to zero. -/
theorem abs_error_contraction_le
    (v : Tooth → E) (support : Finset Tooth) (error : Tooth → Tooth → ℝ) :
    |∑ m ∈ support, ∑ n ∈ support, error m n * ⟪v m, v n⟫| ≤
      ∑ m ∈ support, ∑ n ∈ support,
        |error m n| * ‖v m‖ * ‖v n‖ := by
  calc
    |∑ m ∈ support, ∑ n ∈ support, error m n * ⟪v m, v n⟫| ≤
        ∑ m ∈ support, |∑ n ∈ support, error m n * ⟪v m, v n⟫| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ support, ∑ n ∈ support,
        |error m n * ⟪v m, v n⟫| := by
      apply Finset.sum_le_sum
      intro m hm
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ support, ∑ n ∈ support,
        |error m n| * ‖v m‖ * ‖v n‖ := by
      apply Finset.sum_le_sum
      intro m hm
      apply Finset.sum_le_sum
      intro n hn
      rw [abs_mul]
      have hinner : |(⟪v m, v n⟫ : ℝ)| ≤ ‖v m‖ * ‖v n‖ := by
        simpa only [Real.norm_eq_abs] using
          (norm_inner_le_norm (𝕜 := ℝ) (v m) (v n))
      simpa only [mul_assoc] using
        (mul_le_mul_of_nonneg_left hinner (abs_nonneg (error m n)))

#print axioms harmonicSynthesisEnergy_nonneg
#print axioms harmonicSynthesisEnergy_eq_gram_contraction
#print axioms harmonicSynthesisEnergy_eq_sum_normSq_of_delta
#print axioms harmonicSynthesisEnergy_eq_sum_normSq_add_error
#print axioms abs_error_contraction_le

end

end RHClose.GlobalPeterssonLift
