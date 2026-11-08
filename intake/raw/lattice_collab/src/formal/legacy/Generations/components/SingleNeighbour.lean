import Mathlib

/-!
# Late generations: the single-neighbour lemma

A tooth at a zero of the generation-`L` comb has protection `L + Σ_j sin (L d_j) / d_j`
(own main lobe `L`, one tone per neighbour at signed distance `d_j`).
A single neighbour can never cut the protection below `(1 - 1/π) L`, and it only helps
(`≥ L`) while it is unresolved (`L |d| ≤ π`).
-/

open Real

namespace Generations

/-- The tone of one neighbour is even in the distance. -/
lemma tone_neg (L d : ℝ) : sin (L * -d) / -d = sin (L * d) / d := by
  rw [mul_neg, sin_neg, neg_div_neg_eq]

/-- An unresolved neighbour (`0 < L * d ≤ π`) only helps. -/
lemma tone_nonneg_of_unresolved {L d : ℝ} (hd : 0 < d) (hL : 0 ≤ L) (h : L * d ≤ π) :
    0 ≤ sin (L * d) / d :=
  div_nonneg (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hL hd.le) h) hd.le

/-- **Single-neighbour lemma.** For `L > 0` and any nonzero distance `d`,
`L + sin (L d) / d ≥ (1 - 1/π) L`. -/
theorem single_neighbour {L d : ℝ} (hL : 0 < L) (hd : d ≠ 0) :
    (1 - 1 / π) * L ≤ L + sin (L * d) / d := by
  -- reduce to `d > 0`
  wlog hpos : 0 < d generalizing d
  · have hneg : 0 < -d := by
      rcases lt_or_gt_of_ne hd with h | h
      · linarith
      · exact absurd h hpos
    have := this (neg_ne_zero.mpr hd) hneg
    rwa [tone_neg] at this
  have hpi : 0 < π := pi_pos
  by_cases h : L * d ≤ π
  · have := tone_nonneg_of_unresolved hpos hL.le h
    have : (1 - 1 / π) * L ≤ L := by
      have : 0 ≤ 1 / π * L := by positivity
      nlinarith
    linarith
  · push_neg at h
    -- resolved neighbour: the tone is at least `-1/d`, and `1/d < L/π`
    have hsin : -1 / d ≤ sin (L * d) / d := by
      apply div_le_div_of_nonneg_right (neg_one_le_sin _) hpos.le
    have hinv : 1 / d < L / π := by
      rw [div_lt_div_iff₀ hpos hpi]; linarith
    have : -1 / d = -(1 / d) := by ring
    have key : (1 - 1 / π) * L = L - L / π := by ring
    rw [key]; linarith

/-- While a neighbour is unresolved (`L |d| ≤ π`) it does not reduce the protection at all. -/
theorem single_neighbour_helps {L d : ℝ} (hL : 0 ≤ L) (hd : d ≠ 0) (h : L * |d| ≤ π) :
    L ≤ L + sin (L * d) / d := by
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have h' : L * -d ≤ π := by rwa [abs_of_neg hneg] at h
    have := tone_nonneg_of_unresolved (by linarith : (0 : ℝ) < -d) hL h'
    rw [tone_neg] at this; linarith
  · have h' : L * d ≤ π := by rwa [abs_of_pos hpos] at h
    have := tone_nonneg_of_unresolved hpos hL h'
    linarith

end Generations
