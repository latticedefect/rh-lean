import HistoryMaps

/-! The complete signed history coefficient and its exact outer-count reduction.
The source retains both signs, every ordered shell factor, and both endpoint maps.
Only the scalar sum is reduced; the history type is unchanged. -/
noncomputable section
namespace DesertOctavian.V158
open scoped BigOperators
open Classical

/-- Cardinality of the complete actual shell, viewed in the coefficient field. -/
def shellCard (n : ℕ) : ℝ := Fintype.card (ShellIndex n)

theorem shellCard_pos (n : ℕ) : 0 < shellCard n := by
  unfold shellCard
  rw [Fintype.card_coe]
  exact_mod_cast shell_card_pos n

/-- Count all ordered returns for this retained signed history, using full
original/inserted profile equality at every sphere input. -/
def fullHistoryCount (n : ℕ) (hn : 1 ≤ n) (h : JointHistory) : ℝ :=
  ∑ i : ShellIndex n, ∑ j : ShellIndex n,
    if fullProfileMatch n hn h i j then 1 else 0

/-- Independent outer-profile count, with the same complete ordered returns. -/
def outerCount (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (b : ShellIndex m) : ℝ :=
  ∑ i : ShellIndex n, ∑ j : ShellIndex n,
    if outerProfileMatch n hn m hm b i j then 1 else 0

/-- The signed sum over the full Bool × S₂ × S₃ source, before normalization. -/
def signedHistoryNumerator (n : ℕ) (hn : 1 ≤ n) : ℝ :=
  ∑ h : JointHistory, historySign h * fullHistoryCount n hn h

/-- Original normalization: there is exactly one inverse return-shell cardinality. -/
def signedHistoryCoefficient (n : ℕ) (hn : 1 ≤ n) : ℝ :=
  (shellCard 2 * shellCard 3 * shellCard n * collisionNormalization n)⁻¹ *
    signedHistoryNumerator n hn

/-- Explicit complete source formula, independent of the reduced outer counts. -/
theorem signedHistoryCoefficient_source (n : ℕ) (hn : 1 ≤ n) :
    signedHistoryCoefficient n hn =
      (shellCard 2 * shellCard 3 * shellCard n * collisionNormalization n)⁻¹ *
        ∑ h : JointHistory, ∑ i : ShellIndex n, ∑ j : ShellIndex n,
          historySign h * (if fullProfileMatch n hn h i j then 1 else 0) := by
  simp only [signedHistoryCoefficient, signedHistoryNumerator, fullHistoryCount,
    Finset.mul_sum]

/-- Expand both sign populations without identifying any coincident histories. -/
theorem jointHistory_sum (f : JointHistory → ℝ) :
    (∑ h : JointHistory, f h) =
      (∑ x : ShellIndex 2, ∑ z : ShellIndex 3, f (true, x, z)) +
      (∑ x : ShellIndex 2, ∑ z : ShellIndex 3, f (false, x, z)) := by
  simp only [JointHistory, Fintype.sum_prod_type, Fintype.sum_bool]

theorem fullHistoryCount_pos (n : ℕ) (hn : 1 ≤ n)
    (x : ShellIndex 2) (z : ShellIndex 3) :
    fullHistoryCount n hn (true, x, z) = outerCount n hn 3 (by omega) z := by
  simp only [fullHistoryCount, outerCount, fullProfileMatch_pos]

theorem fullHistoryCount_neg (n : ℕ) (hn : 1 ≤ n)
    (x : ShellIndex 2) (z : ShellIndex 3) :
    fullHistoryCount n hn (false, x, z) = outerCount n hn 2 (by omega) x := by
  simp only [fullHistoryCount, outerCount, fullProfileMatch_neg]

/-- Inner factors disappear from the predicate, but retain their full multiplicity. -/
theorem signedHistoryNumerator_eq (n : ℕ) (hn : 1 ≤ n) :
    signedHistoryNumerator n hn =
      shellCard 2 * (∑ z : ShellIndex 3, outerCount n hn 3 (by omega) z) -
      shellCard 3 * (∑ x : ShellIndex 2, outerCount n hn 2 (by omega) x) := by
  rw [signedHistoryNumerator, jointHistory_sum]
  simp only [historySign_pos, historySign_neg, one_mul,
    neg_one_mul, fullHistoryCount_pos, fullHistoryCount_neg]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_neg_distrib, ← Finset.mul_sum, shellCard]
  simp only [mul_neg, sub_eq_add_neg]

private theorem normalize_count_difference (r₂ r₃ r L P M : ℝ)
    (h₂ : r₂ ≠ 0) (h₃ : r₃ ≠ 0) (hr : r ≠ 0) (hL : L ≠ 0) :
    (r₂ * r₃ * r * L)⁻¹ * (r₂ * P - r₃ * M) =
      (r * L)⁻¹ * ((1 / r₃) * P - (1 / r₂) * M) := by
  field_simp

/-- Exact S₃-average minus S₂-average, for every positive return shell.
The normalization retains one inverse rₙ, with no averaging of the ordered pair. -/
theorem signedHistoryCoefficient_eq (n : ℕ) (hn : 1 ≤ n) :
    signedHistoryCoefficient n hn =
      (shellCard n * collisionNormalization n)⁻¹ *
        ((1 / shellCard 3) * (∑ z : ShellIndex 3, outerCount n hn 3 (by omega) z) -
         (1 / shellCard 2) * (∑ x : ShellIndex 2, outerCount n hn 2 (by omega) x)) := by
  rw [signedHistoryCoefficient, signedHistoryNumerator_eq]
  exact normalize_count_difference _ _ _ _ _ _
    (ne_of_gt (shellCard_pos 2)) (ne_of_gt (shellCard_pos 3))
    (ne_of_gt (shellCard_pos n)) (ne_of_gt (collisionNormalization_pos hn))

end DesertOctavian.V158
