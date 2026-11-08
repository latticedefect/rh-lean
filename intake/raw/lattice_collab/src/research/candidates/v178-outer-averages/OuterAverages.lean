import OuterCorrelation
import MixedShell

/-! Actual complete and profile-complementary outer averages.
All sums retain every ordered return pair and the actual total sphere clock. -/
noncomputable section
namespace DesertOctavian.V178
open scoped BigOperators
open Classical

/-- Complete outer phase sum over the actual outer shell and ordered returns. -/
def outerSum (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m) (t : ℝ) : ℂ :=
  ∑ b : ShellIndex m, ∑ i : ShellIndex n, ∑ j : ShellIndex n,
    V177.outerCorrelation n hn m hm b i j t

/-- Independent complement at each actual (b,i,j), using equality on the whole
sphere. This is not the complement of a classification of the outer index alone. -/
def outerOffProfileSum (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m) (t : ℝ) : ℂ :=
  ∑ b : ShellIndex m, ∑ i : ShellIndex n, ∑ j : ShellIndex n,
    if V158.outerProfileMatch n hn m hm b i j then 0
    else V177.outerCorrelation n hn m hm b i j t

/-- Average only over the outer shell; the ordered return sum is not averaged. -/
def outerAverage (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m) (t : ℝ) : ℂ :=
  (1 / (V158.shellCard m : ℂ)) * outerSum n hn m hm t

/-- Outer-shell average of the independently selected phase complement. -/
def outerOffProfileAverage (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (t : ℝ) : ℂ :=
  (1 / (V158.shellCard m : ℂ)) * outerOffProfileSum n hn m hm t

private theorem jointHistory_sum (f : V158.JointHistory → ℂ) :
    (∑ h : V158.JointHistory, f h) =
      (∑ x : ShellIndex 2, ∑ z : ShellIndex 3, f (true, x, z)) +
      (∑ x : ShellIndex 2, ∑ z : ShellIndex 3, f (false, x, z)) := by
  simp only [V158.JointHistory, Fintype.sum_prod_type, Fintype.sum_bool]

/-- The positive history's complementary indicator is transported using the
all-sphere predicate, with every return pair still present. -/
theorem offProfileTerm_pos (n : ℕ) (hn : 1 ≤ n)
    (x : ShellIndex 2) (z : ShellIndex 3) (i j : ShellIndex n) (t : ℝ) :
    (if V158.fullProfileMatch n hn (true, x, z) i j then 0
      else (V158.historySign (true, x, z) : ℂ) *
        V176.correlation n hn (true, x, z) i j t) =
    (if V158.outerProfileMatch n hn 3 (by omega) z i j then 0
      else V177.outerCorrelation n hn 3 (by omega) z i j t) := by
  simp only [V158.fullProfileMatch_pos, V158.historySign_pos,
    Complex.ofReal_one, one_mul, V177.correlation_pos]

/-- The negative population uses shell two, with the original sign retained. -/
theorem offProfileTerm_neg (n : ℕ) (hn : 1 ≤ n)
    (x : ShellIndex 2) (z : ShellIndex 3) (i j : ShellIndex n) (t : ℝ) :
    (if V158.fullProfileMatch n hn (false, x, z) i j then 0
      else (V158.historySign (false, x, z) : ℂ) *
        V176.correlation n hn (false, x, z) i j t) =
    -(if V158.outerProfileMatch n hn 2 (by omega) x i j then 0
      else V177.outerCorrelation n hn 2 (by omega) x i j t) := by
  simp only [V158.fullProfileMatch_neg, V158.historySign_neg,
    Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, V177.correlation_neg]
  split_ifs <;> simp

/-- Complete source multiplicities before normalization: the positive outer
sum occurs once per shell-two index, and the negative once per shell-three index. -/
theorem fullHistorySum_eq (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (∑ h : V158.JointHistory, ∑ i : ShellIndex n, ∑ j : ShellIndex n,
      (V158.historySign h : ℂ) * V176.correlation n hn h i j t) =
    (V158.shellCard 2 : ℂ) * outerSum n hn 3 (by omega) t -
      (V158.shellCard 3 : ℂ) * outerSum n hn 2 (by omega) t := by
  rw [jointHistory_sum]
  simp only [V158.historySign_pos, V158.historySign_neg,
    Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_one_mul,
    V177.correlation_pos, V177.correlation_neg]
  simp only [outerSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_neg_distrib, ← Finset.mul_sum, V158.shellCard, Complex.ofReal_natCast]
  simp only [mul_neg, sub_eq_add_neg]

/-- The independent off-profile source retains the same complete inner
populations; its indicator is tested separately at every ordered return pair. -/
theorem offProfileHistorySum_eq (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (∑ h : V158.JointHistory, ∑ i : ShellIndex n, ∑ j : ShellIndex n,
      if V158.fullProfileMatch n hn h i j then 0
      else (V158.historySign h : ℂ) * V176.correlation n hn h i j t) =
    (V158.shellCard 2 : ℂ) * outerOffProfileSum n hn 3 (by omega) t -
      (V158.shellCard 3 : ℂ) * outerOffProfileSum n hn 2 (by omega) t := by
  rw [jointHistory_sum]
  simp only [offProfileTerm_pos, offProfileTerm_neg]
  simp only [outerOffProfileSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_neg_distrib, ← Finset.mul_sum, V158.shellCard, Complex.ofReal_natCast]
  simp only [mul_neg, sub_eq_add_neg]

/-- Literal original denominator, with both inner source multiplicities explicit. -/
theorem mixedShell_outerSum (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    V176.mixedShell n hn t = V176.carrier n t *
      ((V176.normalization n : ℂ)⁻¹ *
        ((V158.shellCard 2 : ℂ) * outerSum n hn 3 (by omega) t -
         (V158.shellCard 3 : ℂ) * outerSum n hn 2 (by omega) t)) := by
  rw [V176.mixedShell, fullHistorySum_eq]

/-- The off-profile source has the original denominator and no carrier. -/
theorem offProfile_outerSum (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    V176.offProfile n hn t = (V176.normalization n : ℂ)⁻¹ *
      ((V158.shellCard 2 : ℂ) * outerOffProfileSum n hn 3 (by omega) t -
       (V158.shellCard 3 : ℂ) * outerOffProfileSum n hn 2 (by omega) t) := by
  rw [V176.offProfile, offProfileHistorySum_eq]

private theorem normalize_difference (r₂ r₃ r L P M : ℂ)
    (h₂ : r₂ ≠ 0) (h₃ : r₃ ≠ 0) (hr : r ≠ 0) (hL : L ≠ 0) :
    (r₂ * r₃ * r * L)⁻¹ * (r₂ * P - r₃ * M) =
      (r * L)⁻¹ * ((1 / r₃) * P - (1 / r₂) * M) := by
  field_simp

private theorem normalization_difference (n : ℕ) (hn : 1 ≤ n) (P M : ℂ) :
    (V176.normalization n : ℂ)⁻¹ *
      ((V158.shellCard 2 : ℂ) * P - (V158.shellCard 3 : ℂ) * M) =
    ((V158.shellCard n * collisionNormalization n : ℝ) : ℂ)⁻¹ *
      ((1 / (V158.shellCard 3 : ℂ)) * P - (1 / (V158.shellCard 2 : ℂ)) * M) := by
  simp only [V176.normalization, Complex.ofReal_mul]
  apply normalize_difference
  · exact_mod_cast ne_of_gt (V158.shellCard_pos 2)
  · exact_mod_cast ne_of_gt (V158.shellCard_pos 3)
  · exact_mod_cast ne_of_gt (V158.shellCard_pos n)
  · exact_mod_cast ne_of_gt (collisionNormalization_pos hn)

/-- Exact shell-three minus shell-two average of the actual complete phase
sum, at every real height. Exactly one return-shell cardinality is inverted. -/
theorem mixedShell_eq_outerAverage (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    V176.mixedShell n hn t = V176.carrier n t *
      (((V158.shellCard n * collisionNormalization n : ℝ) : ℂ)⁻¹ *
        (outerAverage n hn 3 (by omega) t - outerAverage n hn 2 (by omega) t)) := by
  rw [mixedShell_outerSum, normalization_difference n hn]
  rfl

/-- Exact shell-three minus shell-two average of the independently defined
whole-profile complement, at every real height, with no carrier prefactor. -/
theorem offProfile_eq_outerAverage (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    V176.offProfile n hn t =
      ((V158.shellCard n * collisionNormalization n : ℝ) : ℂ)⁻¹ *
        (outerOffProfileAverage n hn 3 (by omega) t -
         outerOffProfileAverage n hn 2 (by omega) t) := by
  rw [offProfile_outerSum, normalization_difference n hn]
  rfl

end DesertOctavian.V178
