import PrimeSquareSeparator

/-! Complete ordered norm-two sums cannot be represented by weighted norm-four
single-shell sums on all coordinate-polynomial observables. The normalized
probability-average form is included. No claim about the restricted natural
clock family or the signed mixed gate follows from these statements. -/
noncomputable section
namespace DesertOctavian.V202
open scoped BigOperators
attribute [local irreducible] shell

def wordSum (f : ClockSphere → ℝ) (y : ClockSphere) : ℝ :=
  ∑ a : ShellIndex 2, ∑ b : ShellIndex 2,
    f (V158.returnMap 2 (by omega) a b y)

def weightedSingleSum (w : ShellIndex 4 → ℝ) (f : ClockSphere → ℝ)
    (y : ClockSphere) : ℝ :=
  ∑ c : ShellIndex 4, w c * f (V158.shellMap 4 (by omega) c y)

def wordAverage (f : ClockSphere → ℝ) (y : ClockSphere) : ℝ :=
  ((Fintype.card (ShellIndex 2) : ℝ) ^ 2)⁻¹ * wordSum f y

theorem wordSum_separator_pos : 0 < wordSum sphereSeparator witnessY := by
  have hn (a b : ShellIndex 2) :
      0 ≤ sphereSeparator (V158.returnMap 2 (by omega) a b witnessY) :=
    separator_nonneg _
  have hi : 0 < ∑ b : ShellIndex 2,
      sphereSeparator (V158.returnMap 2 (by omega) witnessA b witnessY) :=
    lt_of_lt_of_le separator_pair_pos
      (Finset.single_le_sum (fun b _ => hn witnessA b) (Finset.mem_univ witnessB))
  exact lt_of_lt_of_le hi
    (Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => hn a b))
      (Finset.mem_univ witnessA))

theorem weightedSingleSum_separator_zero (w : ShellIndex 4 → ℝ) :
    weightedSingleSum w sphereSeparator witnessY = 0 := by
  simp only [weightedSingleSum, separator_single_zero, mul_zero, Finset.sum_const_zero]

theorem wordAverage_separator_pos : 0 < wordAverage sphereSeparator witnessY := by
  have hc : 0 < (Fintype.card (ShellIndex 2) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  exact mul_pos (inv_pos.mpr (sq_pos_of_pos hc)) wordSum_separator_pos

/-- Arbitrary real weights cannot reproduce even this one nonnegative
coordinate polynomial at this one actual unit-sphere input. -/
theorem wordSum_separator_ne (w : ShellIndex 4 → ℝ) :
    wordSum sphereSeparator witnessY ≠ weightedSingleSum w sphereSeparator witnessY := by
  rw [weightedSingleSum_separator_zero]
  exact ne_of_gt wordSum_separator_pos

theorem wordAverage_separator_ne (w : ShellIndex 4 → ℝ) :
    wordAverage sphereSeparator witnessY ≠ weightedSingleSum w sphereSeparator witnessY := by
  rw [weightedSingleSum_separator_zero]
  exact ne_of_gt wordAverage_separator_pos

/-- Full operator nonrepresentation on all coordinate-polynomial observables,
with the original return order and every ordered pair present. -/
theorem no_weighted_single_polynomial_representation :
    ¬ ∃ w : ShellIndex 4 → ℝ,
      ∀ (P : MvPolynomial (Fin 8) ℝ) (y : ClockSphere),
        wordSum (fun z => MvPolynomial.eval (unweigh z) P) y =
          weightedSingleSum w (fun z => MvPolynomial.eval (unweigh z) P) y := by
  rintro ⟨w, hw⟩
  have h := hw separatorPolynomial witnessY
  simp only [separatorPolynomial_eval] at h
  exact wordSum_separator_ne w h

theorem no_weighted_single_polynomial_average_representation :
    ¬ ∃ w : ShellIndex 4 → ℝ,
      ∀ (P : MvPolynomial (Fin 8) ℝ) (y : ClockSphere),
        wordAverage (fun z => MvPolynomial.eval (unweigh z) P) y =
          weightedSingleSum w (fun z => MvPolynomial.eval (unweigh z) P) y := by
  rintro ⟨w, hw⟩
  have h := hw separatorPolynomial witnessY
  simp only [separatorPolynomial_eval] at h
  exact wordAverage_separator_ne w h

end DesertOctavian.V202
