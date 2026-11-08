import BaselineBounds
import FrameTests

noncomputable section
namespace DesertOctavian.V201
open scoped BigOperators
open Classical

def preservingCount (n : ℕ) (hn : 1 ≤ n) : ℕ :=
  ∑ b : ShellIndex n, if V159.preservingProfile n hn b then 1 else 0

theorem preservingCount_cast (n : ℕ) (hn : 1 ≤ n) :
    (preservingCount n hn : ℝ) =
      ∑ b : ShellIndex n, if V159.preservingProfile n hn b then 1 else 0 := by
  simp [preservingCount]

/-- Every counted transverse frame is an actual profile-preserving outer. -/
theorem transverseCount_le_preservingCount (n : ℕ) (hn : 1 ≤ n) :
    transverseCount n ≤ preservingCount n hn := by
  rw [show transverseCount n =
      ∑ b : ShellIndex n, if transverseFrame ((V171.shellFrameEquiv n b).val)
        then (1 : ℕ) else 0 from (shell_indicator_sum_eq_filter_length n transverseFrame).symm]
  unfold preservingCount
  apply Finset.sum_le_sum
  intro b hb
  by_cases ht : transverseFrame ((V171.shellFrameEquiv n b).val)
  · have ht' := ht
    simp only [transverseFrame, frameRaw_shellFrame] at ht'
    simp [ht, preservingProfile_of_transverse n hn b ht'.1 ht'.2]
  · simp [ht]

/-- The raw scalar test is necessary only; its full count is a rigorous upper bound. -/
theorem preservingCount_le_scalarCount (n : ℕ) (hn : 1 ≤ n) :
    preservingCount n hn ≤ scalarCount n := by
  rw [show scalarCount n =
      ∑ b : ShellIndex n, if scalarFrame ((V171.shellFrameEquiv n b).val)
        then (1 : ℕ) else 0 from (shell_indicator_sum_eq_filter_length n scalarFrame).symm]
  unfold preservingCount
  apply Finset.sum_le_sum
  intro b hb
  by_cases hp : V159.preservingProfile n hn b
  · have hs : scalarFrame ((V171.shellFrameEquiv n b).val) := by
      rw [scalarFrame_iff, frameRaw_shellFrame]
      exact preservingProfile_rawUnitTest n hn b hp
    simp [hp, hs]
  · simp [hp]

/-- A one-sided comparison on the unchanged complete-shell baseline. -/
theorem c_id_le_count_bound :
    V159.c_id ≤ (scalarCount 3 : ℝ)/6720 - (transverseCount 2 : ℝ)/2160 := by
  have hu : (preservingCount 3 (by omega) : ℝ) ≤ scalarCount 3 := by
    exact_mod_cast preservingCount_le_scalarCount 3 (by omega)
  have hl : (transverseCount 2 : ℝ) ≤ preservingCount 2 (by omega) := by
    exact_mod_cast transverseCount_le_preservingCount 2 (by omega)
  have hc : V159.c_id =
      (1/V158.shellCard 3)*(preservingCount 3 (by omega) : ℝ) -
      (1/V158.shellCard 2)*(preservingCount 2 (by omega) : ℝ) :=
    (congrArg₂ (fun u v : ℝ => (1/V158.shellCard 3)*u-(1/V158.shellCard 2)*v)
      (preservingCount_cast 3 (by omega)) (preservingCount_cast 2 (by omega))).symm
  calc
    V159.c_id = (1/V158.shellCard 3)*(preservingCount 3 (by omega) : ℝ) -
        (1/V158.shellCard 2)*(preservingCount 2 (by omega) : ℝ) := hc
    _ = (1/6720)*(preservingCount 3 (by omega) : ℝ) -
        (1/2160)*(preservingCount 2 (by omega) : ℝ) :=
      congrArg₂ (· - ·)
        (congrArg (fun z : ℝ => (1/z)*(preservingCount 3 (by omega) : ℝ)) shellCard_three)
        (congrArg (fun z : ℝ => (1/z)*(preservingCount 2 (by omega) : ℝ)) shellCard_two)
    _ ≤ (scalarCount 3 : ℝ)/6720 - (transverseCount 2 : ℝ)/2160 := by
      simpa only [div_eq_mul_inv, one_mul, mul_comm] using
        sub_le_sub (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 1/6720))
          (mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℝ) ≤ 1/2160))

end DesertOctavian.V201
