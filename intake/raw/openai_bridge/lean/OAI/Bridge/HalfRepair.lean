import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Moving OpenAI's boundary to `½`: what breaks, the repair, and what the repair breaks (2026-10-22)

**The test.** Every `41999/48000` in OpenAI's trunk (`OAI/NumberTheory`, 82 files, 479 occurrences) was set to `1/2`
in the working tree and the final theorem rebuilt (then reverted; the committed tree is unchanged). Six proofs in
three modules fail:
* `ParametersCentralBudget.lean:24` — `13/16 + t + 2t ≤ θ`: the **central budget** needs the row exponent below the
  boundary;
* `Detector/EulerRegion.lean:32, 38, 57, 58` — the Euler-correction coordinates (`‖D‖ ≤ Q^{−Re x}` and its products)
  no longer reach the exponent `−18149/10000` the correction bound needs;
* `Supremum.lean:42` — the **low side**: the signal's normalized exponent `θ − 11/16` must match what the low side
  proves, `‖low‖ ≤ C·Z^{8999/48000 + 256ε}` at OpenAI's geometry `X = Z^{17/48}`, `Y = Z^{5747/12000}`
  (`Detector/LowCommonBound.lean:39`). At `θ = ½` it would have to be `−3/16`.

**The repair.** The `13/16` is OpenAI's row exponent `h = 1 + ℓ − l_x` with slot length `ℓ = 1/6` and `l_x = 17/48`
(`openai_row_exponent`); it is a design choice. So shorten the rows: take `h + 3t ≤ ½`.

**What the repair breaks.** The probe's low side (paper eq. 5.10–5.11, modelled as `Bridge.Ceiling.Design.low`;
in OpenAI's Lean the exponent of `LowCommonBound`),
`1 − z₀ h + b/12 + P ≤ θ` with `b, P ≥ 0`, needs `z₀ h ≥ 1 − θ`. Together with the central budget `h ≤ θ`:
`θ ≥ 1/(1 + z₀)` (`central_low_floor`). With the cubic theta's `z₀ = 1/6` that is `θ ≥ 6/7` (`floor_cubic`): no row
length repairs `½` — it needs `h ≥ 3` from the low side and `h < ½` from the central budget (`half_rows_conflict`).
`½` would need `z₀ ≥ 1` (`half_needs_gain_one`): a theta gaining at least one unit per unit of completed row length.
For `z₀ = ½` the same floor is `2/3` (`floor_half`), the `2/3` wall of `ProbeOnly` and `MotiveEuler`.

**With the photon split wired in.** `GramPhotonSplit.low_exponent_of_split` replaces OpenAI's low loss `b/12` by
`max(0, b/12 − κ/2)`, which is `0` once the rows' photon fraction gives `κ ≥ b/6` (`photon_split_removes_loss`). The
floor never used `b` (`photon_split_floor`): it is still `θ ≥ 1/(1 + z₀)`, `6/7` for the cubic theta. So the
photon split, with its open inputs supplied, could move OpenAI's boundary from `41999/48000` at most to `6/7`; it
does not reach `½`. The `½` obstruction is the pair (central budget, theta gain `z₀ = 1/6`), not the `b/12` loss.

**The photon gain.** `FieldWall`: with `n`-th power residue symbols the gain is `z₀ = 1/n`. The trivial symbol
`n = 1` (the photon) gives `z₀ = 1`, and then the floor `1/(1 + z₀)` is exactly `½` (`floor_photon`). The full
`Ceiling.Design` system plus the central budget, solved as an LP (`side-notes/photon_gain/lp.py`), reproduces
`5/6`, `583/832`, `6/7` at `z₀ = 1/6` and gives `0.5337` at `z₀ = 1` (the supply condition `7h ≤ 37ℓ` binds) — but
`0.394 < ½` at `z₀ = 2`, which is impossible (zeros on the line exist). So for `z₀` well above `1/6` the
sextic-derived constraints are not the right ones, and the `0.5337` is not evidence either way. Whether a
detector with the photon's gain exists — OpenAI's cancellation comes from the sextic symbols, which the trivial
symbol does not have — is a construction question these inequalities cannot settle.
-/

namespace OAI.Bridge.HalfRepair

/-- OpenAI's row exponent: `1 + ℓ − l_x = 13/16` at `ℓ = 1/6`, `l_x = 17/48`. -/
theorem openai_row_exponent : (1 : ℝ) + 1 / 6 - 17 / 48 = 13 / 16 := by norm_num

/-- **The floor of the repair.** Central budget `h + 3t ≤ θ` and low side `1 − z₀ h + b/12 + P ≤ θ` give
`1 ≤ θ (1 + z₀)`. -/
theorem central_low_floor {z0 h θ b P t : ℝ} (hz : 0 ≤ z0) (hb : 0 ≤ b) (hP : 0 ≤ P) (ht : 0 ≤ t)
    (hcentral : h + 3 * t ≤ θ) (hlow : 1 - z0 * h + b / 12 + P ≤ θ) : 1 ≤ θ * (1 + z0) := by
  have hh : h ≤ θ := by linarith
  have : z0 * h ≤ z0 * θ := mul_le_mul_of_nonneg_left hh hz
  nlinarith

/-- With the cubic theta's gain `z₀ = 1/6` the boundary cannot go below `6/7`. -/
theorem floor_cubic {h θ b P t : ℝ} (hb : 0 ≤ b) (hP : 0 ≤ P) (ht : 0 ≤ t)
    (hcentral : h + 3 * t ≤ θ) (hlow : 1 - 1 / 6 * h + b / 12 + P ≤ θ) : 6 / 7 ≤ θ := by
  have := central_low_floor (by norm_num) hb hP ht hcentral hlow
  linarith

/-- With gain `z₀ = ½` the floor is the `2/3` wall. -/
theorem floor_half {h θ b P t : ℝ} (hb : 0 ≤ b) (hP : 0 ≤ P) (ht : 0 ≤ t)
    (hcentral : h + 3 * t ≤ θ) (hlow : 1 - 1 / 2 * h + b / 12 + P ≤ θ) : 2 / 3 ≤ θ := by
  have := central_low_floor (by norm_num) hb hP ht hcentral hlow
  linarith

/-- **The conflict at `½`:** the central budget wants `h < ½`, the low side (cubic theta) wants `h ≥ 3`. -/
theorem half_rows_conflict {h b P t : ℝ} (hb : 0 ≤ b) (hP : 0 ≤ P) (ht : 0 < t)
    (hcentral : h + 3 * t ≤ 1 / 2) (hlow : 1 - 1 / 6 * h + b / 12 + P ≤ 1 / 2) : False := by
  have h3 : 3 ≤ h := by linarith
  linarith

/-- **What `½` needs:** a theta gain `z₀ ≥ 1`. -/
theorem half_needs_gain_one {z0 h b P t : ℝ} (hz : 0 ≤ z0) (hb : 0 ≤ b) (hP : 0 ≤ P) (ht : 0 ≤ t)
    (hcentral : h + 3 * t ≤ 1 / 2) (hlow : 1 - z0 * h + b / 12 + P ≤ 1 / 2) : 1 ≤ z0 := by
  have := central_low_floor hz hb hP ht hcentral hlow
  linarith

/-- **The photon split removes the `b/12`** once `κ ≥ b/6`. -/
theorem photon_split_removes_loss {b κ : ℝ} (hκ : b / 6 ≤ κ) : max 0 (b / 12 - κ / 2) = 0 :=
  max_eq_left (by linarith)

/-- **The floor with the photon-split low side** `1 − z₀ h + max(0, b/12 − κ/2) + P ≤ θ`: unchanged. -/
theorem photon_split_floor {z0 h θ b κ P t : ℝ} (hz : 0 ≤ z0) (hP : 0 ≤ P) (ht : 0 ≤ t)
    (hcentral : h + 3 * t ≤ θ) (hlow : 1 - z0 * h + max 0 (b / 12 - κ / 2) + P ≤ θ) :
    1 ≤ θ * (1 + z0) :=
  central_low_floor (b := 0) hz le_rfl hP ht hcentral (by
    have := le_max_left 0 (b / 12 - κ / 2); linarith)

/-- **The photon gain `z₀ = 1` (`n = 1`): the floor is exactly `½`.** -/
theorem floor_photon {h θ b P t : ℝ} (hb : 0 ≤ b) (hP : 0 ≤ P) (ht : 0 ≤ t)
    (hcentral : h + 3 * t ≤ θ) (hlow : 1 - 1 * h + b / 12 + P ≤ θ) : 1 / 2 ≤ θ := by
  have := central_low_floor (by norm_num) hb hP ht hcentral hlow
  linarith

/-- OpenAI's boundary sits above the cubic floor: `6/7 < 41999/48000`. -/
theorem openai_above_floor : (6 / 7 : ℝ) < 41999 / 48000 := by norm_num

end OAI.Bridge.HalfRepair

#print axioms OAI.Bridge.HalfRepair.central_low_floor
#print axioms OAI.Bridge.HalfRepair.half_rows_conflict
#print axioms OAI.Bridge.HalfRepair.half_needs_gain_one
#print axioms OAI.Bridge.HalfRepair.photon_split_floor
