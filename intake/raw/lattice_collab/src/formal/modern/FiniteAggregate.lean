import ActualCount

/-! The complete complementary outer-shell average. The finite family of
constants is chosen before the return-shell index, retaining the literal
outer count, every outer-shell element and the original averaging weight. -/
noncomputable section
namespace DesertOctavian.V170
open scoped BigOperators
open Classical

/-- The nonpreserving part of the complete actual outer-shell average. -/
def complementaryAverage (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m) : ℝ :=
  (1 / V158.shellCard m) * ∑ b : ShellIndex m,
    if ¬ V159.preservingProfile m hm b then V158.outerCount n hn m hm b else 0

theorem complementaryAverage_nonneg (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) :
    0 ≤ complementaryAverage n hn m hm := by
  unfold complementaryAverage
  apply mul_nonneg (one_div_nonneg.mpr (le_of_lt (V158.shellCard_pos m)))
  apply Finset.sum_nonneg
  intro b _
  by_cases hb : ¬ V159.preservingProfile m hm b
  · simp only [if_pos hb]
    unfold V158.outerCount
    positivity
  · simp only [if_neg hb, le_refl]

/-- For each fixed complete outer shell, one nonnegative constant bounds its
complementary average before every positive return shell. -/
theorem complementaryAverage_le_quadratic (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (hn : 1 ≤ n),
      complementaryAverage n hn m hm ≤ C * (n : ℝ) ^ 2 := by
  have hchoose : ∀ b : ShellIndex m, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (hn : 1 ≤ n),
        (if ¬ V159.preservingProfile m hm b then
          V158.outerCount n hn m hm b else 0) ≤ C * (n : ℝ) ^ 2 := by
    intro b
    by_cases hb : ¬ V159.preservingProfile m hm b
    · obtain ⟨C, hC, hbound⟩ := V169.outerCount_le_quadratic m hm b hb
      exact ⟨C, hC, fun n hn => by simpa only [if_pos hb] using hbound n hn⟩
    · exact ⟨0, le_rfl, fun n hn => by simp only [if_neg hb, zero_mul, le_refl]⟩
  choose C hC hbound using hchoose
  have hw : 0 ≤ 1 / V158.shellCard m :=
    one_div_nonneg.mpr (le_of_lt (V158.shellCard_pos m))
  refine ⟨(1 / V158.shellCard m) * (∑ b : ShellIndex m, C b),
    mul_nonneg hw (Finset.sum_nonneg (fun b _ => hC b)), ?_⟩
  intro n hn
  unfold complementaryAverage
  calc
    _ ≤ (1 / V158.shellCard m) *
        (∑ b : ShellIndex m, C b * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun b _ => hbound b n hn)) hw
    _ = ((1 / V158.shellCard m) * (∑ b : ShellIndex m, C b)) *
        (n : ℝ) ^ 2 := by rw [← Finset.sum_mul, mul_assoc]

end DesertOctavian.V170
