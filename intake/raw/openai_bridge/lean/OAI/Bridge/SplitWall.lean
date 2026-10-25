import OAI.Bridge.GeneralRowNorm
import OAI.Bridge.EndpointTheta

/-!
# The low side if the photon split removes `b/12` (2026-10-20)

This file is conditional. It keeps three kinds of input apart.

**Proved in the edited chain** (OpenAI's files edited in place, sorry-free):
* `EndpointTheta.low_side_new`: the low side is `1 − h/6 + b/12`, equal to `41999/48000` at the chain's geometry.
* `EndpointTheta.new_low_lengths`: Gram length `l_y − 11b/6 ≥ 1/12` (at `d = 0`).
* `GeneralRowNorm.general_reflected_exponent`: when `M + ℓ ≤ 1` the row norm costs `((1 + 3ℓ − 2M)/4)₊ / 2`.

**Inferred, not a proved cost:** `GeneralRowNorm.long_dual_breaks_row_norm` shows only that the row-norm lemma
fails when `M + ℓ > 1`, with an excess of at least `(M + ℓ − 1)/2`. Here that excess is used as a penalty.

**Assumed, open:** the `b/12` is removed. `GramPhotonSplit.low_exponent_of_split` removes it only under the input
`κ ≥ b/6` (`hrowph` in `LowPhotonBound`), which is not proved.

Under all three, with the theta gain `z₀` as a parameter (`1/6` in the chain):
* `split_low_wall`: `σ₀ ≥ 1 − 147 z₀/160` for `0 ≤ z₀ ≤ 10/21`; attained (`split_low_wall_attained`).
* `split_sextic`: at `z₀ = 1/6`, `271/320`.
* `split_not_half`: every `z₀ ≤ 10/21` leaves `σ₀ ≥ 9/16`.
* `low_with_gram_eq_chain`: with `b/12` kept, the chain's geometry gives exactly `41999/48000`.

This is the low side only. It says nothing about the high side or about the photon tower, Mellin and `hwin` route.
-/

namespace OAI.Bridge.SplitWall

open OAI.Bridge.EndpointTheta

/-- **The chain's geometry, with `b/12` kept, meets the constraints at `thetaNew`.** -/
theorem low_with_gram_eq_chain :
    1 - (1 / 6 : ℝ) * (1 + 1 / 6 - 17 / 48) + (lyNew - 17 / 48) / 12 + 0 + 0 = thetaNew ∧
      ((17 / 48 : ℝ) + lyNew + 1 / 6 - 1) / 2 ≤ 0 ∧
      (1 + 3 * (1 / 6 : ℝ) - 2 * (17 / 48 + lyNew)) / 8 ≤ 0 ∧
      (1 / 12 : ℝ) ≤ lyNew - 11 * (lyNew - 17 / 48) / 6 := by
  unfold lyNew thetaNew
  norm_num

/-- **The low side after the photon split.** `b/12` removed; row-norm loss, long-dual penalty and Gram length
as in the edited chain. For theta gain `0 ≤ z₀ ≤ 10/21`: `σ₀ ≥ 1 − 147 z₀/160`. -/
theorem split_low_wall {z0 σ0 lx ly ell b P Pm : ℝ} (hz0 : 0 ≤ z0) (hz1 : z0 ≤ 10 / 21)
    (hP : 0 ≤ P) (hPm : 0 ≤ Pm) (hly : ly = lx + b)
    (hlow : 1 - z0 * (1 + ell - lx) + P + Pm ≤ σ0) (hpen : (lx + ly + ell - 1) / 2 ≤ P)
    (hmk : (1 + 3 * ell - 2 * (lx + ly)) / 8 ≤ Pm) (hgr : 1 / 12 ≤ ly - 11 * b / 6) :
    1 - 147 * z0 / 160 ≤ σ0 := by
  subst hly
  have e1 : 21 * z0 / 10 * ((1 + 3 * ell - 2 * (lx + (lx + b))) / 8) ≤ 21 * z0 / 10 * Pm :=
    mul_le_mul_of_nonneg_left hmk (by linarith)
  have e2 : 17 * z0 / 40 * ((lx + (lx + b) + ell - 1) / 2) ≤ 17 * z0 / 40 * P :=
    mul_le_mul_of_nonneg_left hpen (by linarith)
  have e3 : 3 * z0 / 8 * (1 / 12) ≤ 3 * z0 / 8 * ((lx + b) - 11 * b / 6) :=
    mul_le_mul_of_nonneg_left hgr (by linarith)
  have e4 : 21 * z0 / 10 * Pm ≤ Pm := by nlinarith
  have e5 : 17 * z0 / 40 * P ≤ P := by nlinarith
  nlinarith

/-- The bound is attained: `l_x = 9/32`, `l_y = 83/160`, `ℓ = 1/5`, `b = 19/80`, no penalty, no row-norm loss,
Gram tight. -/
theorem split_low_wall_attained (z0 : ℝ) :
    1 - z0 * (1 + 1 / 5 - 9 / 32) + 0 + 0 = 1 - 147 * z0 / 160 ∧
      ((9 / 32 : ℝ) + 83 / 160 + 1 / 5 - 1) / 2 ≤ 0 ∧
      (1 + 3 * (1 / 5 : ℝ) - 2 * (9 / 32 + 83 / 160)) / 8 ≤ 0 ∧
      (1 / 12 : ℝ) = 83 / 160 - 11 * (19 / 80) / 6 ∧ (83 / 160 : ℝ) = 9 / 32 + 19 / 80 := by
  refine ⟨by ring, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- At the chain's sextic gain the low-side wall drops from `thetaNew` to `271/320`. -/
theorem split_sextic : 1 - 147 * (1 / 6 : ℝ) / 160 = 271 / 320 ∧ (271 / 320 : ℝ) < thetaNew := by
  unfold thetaNew; norm_num

/-- **No gain `z₀ ≤ 10/21` reaches `½`** on the low side after the split. -/
theorem split_not_half {z0 σ0 lx ly ell b P Pm : ℝ} (hz0 : 0 ≤ z0) (hz1 : z0 ≤ 10 / 21)
    (hP : 0 ≤ P) (hPm : 0 ≤ Pm) (hly : ly = lx + b)
    (hlow : 1 - z0 * (1 + ell - lx) + P + Pm ≤ σ0) (hpen : (lx + ly + ell - 1) / 2 ≤ P)
    (hmk : (1 + 3 * ell - 2 * (lx + ly)) / 8 ≤ Pm) (hgr : 1 / 12 ≤ ly - 11 * b / 6) :
    9 / 16 ≤ σ0 := by
  have := split_low_wall hz0 hz1 hP hPm hly hlow hpen hmk hgr
  nlinarith

end OAI.Bridge.SplitWall

#print axioms OAI.Bridge.SplitWall.low_with_gram_eq_chain
#print axioms OAI.Bridge.SplitWall.split_low_wall
#print axioms OAI.Bridge.SplitWall.split_not_half
