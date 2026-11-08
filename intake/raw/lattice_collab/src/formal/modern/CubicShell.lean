import OddSplit
import OddSum

namespace DesertOctavian.V174

/-- Exact cubic lower count on the complete, literal eight-square carrier. -/
theorem eightSquareCount_cubic (n : ℕ) :
    2 * n ^ 3 + n ≤ 3 * V171.eightSquareCount n := by
  rw [← oddSplitSum_cubic]
  exact Nat.mul_le_mul_left 3 (oddSplitSum_le_eightSquareCount n)

/-- Every original shell has this cubic lower bound, including the zero shell.
The original lattice, signs, multiplicities and physical scale are unchanged. -/
theorem shellCard_cubic (n : ℕ) :
    2 * (n : ℝ) ^ 3 + n ≤ 3 * V158.shellCard n := by
  have hcount : 2 * (n : ℝ) ^ 3 + n ≤ 3 * (V171.eightSquareCount n : ℝ) := by
    exact_mod_cast eightSquareCount_cubic n
  have hbridge := V171.eightSquareCount_le_shellCard n
  linarith

theorem shellCard_cubic_lower (n : ℕ) :
    (2 / 3 : ℝ) * (n : ℝ) ^ 3 ≤ V158.shellCard n := by
  have h := shellCard_cubic n
  have hn : 0 ≤ (n : ℝ) := by positivity
  linarith

/-- The literal denominator from the actual signed residual has cubic growth. -/
theorem denominator_cubic (n : ℕ) (hn : 1 ≤ n) :
    4 * (n : ℝ) ^ 3 + 2 * n ≤
      3 * (V158.shellCard n * collisionNormalization n) := by
  have hS := shellCard_cubic n
  have hL := mul_le_mul_of_nonneg_left (collisionNormalization_two_le hn)
    (le_of_lt (V158.shellCard_pos n))
  linarith

theorem denominator_cubic_lower (n : ℕ) (hn : 1 ≤ n) :
    (4 / 3 : ℝ) * (n : ℝ) ^ 3 ≤ V158.shellCard n * collisionNormalization n := by
  have hD := denominator_cubic n hn
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  linarith

end DesertOctavian.V174
