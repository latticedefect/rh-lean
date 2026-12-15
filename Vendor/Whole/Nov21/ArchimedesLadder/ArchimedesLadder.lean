-- MOVED from intake/raw/plans_2026-11-21/archimedes_ladder/ArchimedesLadder.lean@b75b7a677 (whole file, raw).
import Mathlib

/-!
# ArchimedesLadder: π from the triangles round the circle, and the ladder's doubling

Tom, 2026-11-21: "and then pi comes from how many triangles you can stuff around that circle to give pi".

Archimedes doubled the polygon round a circle, 6, 12, 24, 48, 96 sides; the record's rungs are 3, 6, 12, 24, 48
(`RH.ChessboardRungs.rungs`). With `t = 2 cos θ`, doubling the angle is the ladder's doubling `t ↦ t² − 2`
(`RH.ExponentLadder.pw_double_norm`, `RH.ChessboardRungs.pairLadder_sq`); doubling the number of triangles halves the angle,
`t ↦ √(2 + t)`, the same law run backwards. Mathlib's `Real.sqrtTwoAddSeries` is that halving, and its polygon bounds
(`Real.pi_gt_sqrtTwoAddSeries`, `Real.pi_lt_sqrtTwoAddSeries`) are Archimedes'.

* `two_cos_double`: `2 cos 2θ = (2 cos θ)² − 2`.
* `ladder_of_halving`: `sqrtTwoAddSeries 0 (n + 1)² − 2 = sqrtTwoAddSeries 0 n`: halving, squared back, is the doubling.
* `two_cos_pi_div_two_pow`: `2 cos(π/2ⁿ⁺¹) = sqrtTwoAddSeries 0 n`.
* `triangles_tendsto_pi`: the inscribed `2ⁿ⁺¹`-gon's half perimeter `2ⁿ⁺¹ √(2 − sqrtTwoAddSeries 0 n)` tends to `π`.
* `hexagon_start`, `hexagon_ladder`: from Archimedes' hexagon, `t_k = 2 cos(π/(3·2ᵏ))` has `t₀ = 1` and `t_{k+1}² − 2 = t_k`: the
  polygons with `3·2ᵏ` sides, the record's rungs, on the ladder.

On the proof path: the ladder's doubling on the cusp side, `|t| ≤ 2`, `t = 2 cos θ` on the circle, where the photon side is
`2 cosh`; the same law that the exponent form proves on every pair, and that Archimedes ran backwards to reach `π`.
-/

set_option autoImplicit false

namespace RH.ArchimedesLadder

open Real Filter Topology

/-- Doubling the angle is the ladder's doubling: `2 cos 2θ = (2 cos θ)² − 2`. -/
theorem two_cos_double (θ : ℝ) : 2 * Real.cos (2 * θ) = (2 * Real.cos θ) ^ 2 - 2 := by
  rw [Real.cos_two_mul]; ring

/-- **Halving, squared back, is the doubling.** `sqrtTwoAddSeries 0 (n + 1)² − 2 = sqrtTwoAddSeries 0 n`. -/
theorem ladder_of_halving (n : ℕ) : sqrtTwoAddSeries 0 (n + 1) ^ 2 - 2 = sqrtTwoAddSeries 0 n := by
  rw [sqrtTwoAddSeries, Real.sq_sqrt (by linarith [sqrtTwoAddSeries_zero_nonneg n])]; ring

/-- `2 cos(π/2ⁿ⁺¹) = sqrtTwoAddSeries 0 n`. -/
theorem two_cos_pi_div_two_pow (n : ℕ) : 2 * Real.cos (π / 2 ^ (n + 1)) = sqrtTwoAddSeries 0 n := by
  rw [cos_pi_over_two_pow]; ring

/-- **π from the triangles.** The half perimeter of the inscribed `2ⁿ⁺¹`-gon tends to `π`. -/
theorem triangles_tendsto_pi :
    Tendsto (fun n : ℕ => 2 ^ (n + 1) * √(2 - sqrtTwoAddSeries 0 n)) atTop (𝓝 π) := by
  have hlo : ∀ n : ℕ, π - 1 / 4 ^ n < 2 ^ (n + 1) * √(2 - sqrtTwoAddSeries 0 n) := fun n => by
    linarith [pi_lt_sqrtTwoAddSeries n]
  have hhi : ∀ n : ℕ, 2 ^ (n + 1) * √(2 - sqrtTwoAddSeries 0 n) ≤ π := fun n => (pi_gt_sqrtTwoAddSeries n).le
  have h4 : Tendsto (fun n : ℕ => π - 1 / (4 : ℝ) ^ n) atTop (𝓝 π) := by
    have : Tendsto (fun n : ℕ => 1 / (4 : ℝ) ^ n) atTop (𝓝 0) := by
      simp only [one_div, ← inv_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using tendsto_const_nhds.sub this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h4 tendsto_const_nhds (fun n => (hlo n).le) hhi

/-- Archimedes' hexagon: `2 cos(π/3) = 1`. -/
theorem hexagon_start : 2 * Real.cos (π / (3 * 2 ^ 0)) = 1 := by
  simp [Real.cos_pi_div_three]

/-- **The polygons with `3·2ᵏ` sides on the ladder.** `t_k = 2 cos(π/(3·2ᵏ))` has `t_{k+1}² − 2 = t_k`. -/
theorem hexagon_ladder (k : ℕ) :
    (2 * Real.cos (π / (3 * 2 ^ (k + 1)))) ^ 2 - 2 = 2 * Real.cos (π / (3 * 2 ^ k)) := by
  rw [← two_cos_double]
  congr 2
  rw [pow_succ]
  field_simp

end RH.ArchimedesLadder
