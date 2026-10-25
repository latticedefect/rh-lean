import OAI.Bridge.DescentA.Detector.CentralExponent
import OAI.Bridge.DescentB.Detector.CentralExponent
import OAI.Bridge.HalfChain.Detector.CentralExponent
import OAI.Bridge.DescentA.Detector.LowGramScale
import OAI.Bridge.DescentB.Detector.LowGramScale

/-!
# The source-margin and Gram-scale leaves are false as stated (2026-10-24)

After `HalfEulerWalls` (the six ½ Euler leaves are false as stated) and `DescentBMotive.noCommonZero_descB_of_half` (the
step-B motive clause follows from `NoCommonZeroAt (½)`), the main chain `HalfChainMotive.riemannHypothesis_half_motive`
has 18 sorry leaves. This file refutes eleven more, with explicit witnesses, against the leaves' own statements
(`example : False := …` feeds each leaf in).

* **Source margins** (`balanced/high/floor_source_margin_{descA,descB,half}`). Each is OpenAI's lemma with the signal
  threshold `θ + c` lowered from `8999/48000`, while OpenAI's source exponent `sourceExponent` is geometric and does
  not move. OpenAI's high and floor lemmas are tight at `8999/48000` (`sourceExponent_high`, `sourceExponent_floor`), so
  any lower threshold breaks them (`high_margin_fails`, `floor_margin_fails`); the balanced bin at `δ = 0`
  (`balancedRowCount 0 y = 1`) fails below `8006/48000 + 1/40000` (`balanced_margin_fails`). Witnesses: high at
  `δ = 0, R = 1, q = 0, d = 13/16`; floor at `q = 1/100, d = 13/16`; balanced at `δ = x = 0, R = 1, d = 13/16`; all
  `Δ = loss = ζ = 0`.
* **Gram scale** (`source_gram_power_{descA,descB}`): the identity's left side is `Z^{8999/24000}` at `δ = 0` for every
  boundary (`gram_power_lhs`), so the recomputed right sides `Z^{1501/12000}`, `Z^{−2999/24000}` are wrong at `Z = 2`
  (`gram_power_fails`).

Not refuted in Lean here: `source_compensated_gram_sqrt_half` (false at `q = L = 1`, `δ = 0` for large `Z`: the left
side is `≥ Z^{17/96}`, the right side `√3·Z^{−3/16}`; exact arithmetic in the sweeps, `agent_sweep_*.md`).

So the chain's remaining leaves are not open steps: they are OpenAI's geometry-dependent bounds evaluated below the
boundary they were tuned for. Repairing them means a per-boundary geometry and a larger theta gain (`Ceiling`,
`HalfRepair`, `PhotonGainTest`), not proofs of these statements.
-/

namespace OAI

noncomputable section

namespace Bridge.MarginWalls
open SevenEighths SevenEighths.ProbeCentralExponent

/-- OpenAI's high-bin source exponent at `δ = 0, q = 0, R = 1, d = 13/16`. -/
theorem sourceExponent_high : sourceExponent ((1 + 0) / 2) (13 / 16) 1 0 = 8999 / 48000 - 331 / 16000 := by
  unfold sourceExponent
  norm_num

/-- OpenAI's floor-bin source exponent at `q = 1/100, d = 13/16`. -/
theorem sourceExponent_floor :
    sourceExponent (51 / 100) (13 / 16) 1 (1 / 100) = 8999 / 48000 - 1137 / 200000 := by
  unfold sourceExponent
  norm_num

/-- The high margin fails for every threshold below OpenAI's `8999/48000`. -/
theorem high_margin_fails {T : ℝ} (hT : T < 8999 / 48000) :
    ¬ (sourceExponent ((1 + 0) / 2) (13 / 16) 1 0 - (T + 0) ≤
      -331 / 16000 - (499 / 8000) * 0 - 0 + (13 / 16) * 0 + 2 * 0) := by
  rw [sourceExponent_high]
  intro h
  linarith

/-- The floor margin fails for every threshold below OpenAI's `8999/48000`. -/
theorem floor_margin_fails {T : ℝ} (hT : T < 8999 / 48000) :
    ¬ (sourceExponent (51 / 100) (13 / 16) 1 (1 / 100) - (T + 0) ≤ -1137 / 200000 - 0 + 2 * 0) := by
  rw [sourceExponent_floor]
  intro h
  linarith

theorem balancedRowCount_zero (y : ℝ) : Endpoint.balancedRowCount 0 y = 1 := by
  unfold Endpoint.balancedRowCount Endpoint.balancedCutoff
  simp

/-- The balanced margin fails at `δ = 0` for every threshold below `8006/48000 + 1/40000`. -/
theorem balanced_margin_fails {T : ℝ} (hT : T < 8999 / 48000 - 331 / 16000 + 1 / 40000) :
    ¬ (sourceExponent ((1 + 0) / 2) (13 / 16) 1 (0 * 0) - (T + 0) ≤
      -1 / 40000 - (51 / 64) * 0 + (13 / 16) * 0 + 2 * 0) := by
  rw [zero_mul, sourceExponent_high]
  intro h
  linarith

/-- The Gram identity's left side at `δ = 0` is `Z^{8999/24000}`, whatever the boundary. -/
theorem gram_power_lhs :
    (2 : ℝ) ^ (17 / 48 : ℝ) * ((2 : ℝ) ^ (499 / 4000 : ℝ)) ^ (1 / 6 : ℝ) * ((2 : ℝ) ^ (5747 / 12000 : ℝ)) ^ (0 : ℝ) =
      (2 : ℝ) ^ (8999 / 24000 : ℝ) := by
  rw [Real.rpow_zero, mul_one, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
  norm_num

/-- The Gram identity fails for every right-hand exponent below `8999/24000`. -/
theorem gram_power_fails {c : ℝ} (hc : c < 8999 / 24000) :
    ¬ ((2 : ℝ) ^ (17 / 48 : ℝ) * ((2 : ℝ) ^ (499 / 4000 : ℝ)) ^ (1 / 6 : ℝ) * ((2 : ℝ) ^ (5747 / 12000 : ℝ)) ^ (0 : ℝ) =
      (2 : ℝ) ^ (c + (5747 / 12000) * 0 : ℝ)) := by
  rw [gram_power_lhs, mul_zero, add_zero]
  intro h
  have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hc
  linarith

/-! ## The leaves, fed in -/

example : False := high_margin_fails (T := 1501 / 24000) (by norm_num)
  (high_source_margin_descA 0 1 0 0 0 0 (13 / 16) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num))
example : False := high_margin_fails (T := -2999 / 48000) (by norm_num)
  (high_source_margin_descB 0 1 0 0 0 0 (13 / 16) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num))
example : False := high_margin_fails (T := -3 / 16) (by norm_num)
  (high_source_margin_half 0 1 0 0 0 0 (13 / 16) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num))

example : False := floor_margin_fails (T := 1501 / 24000) (by norm_num)
  (floor_source_margin_descA (1 / 100) 0 0 (13 / 16) le_rfl le_rfl (by norm_num))
example : False := floor_margin_fails (T := -2999 / 48000) (by norm_num)
  (floor_source_margin_descB (1 / 100) 0 0 (13 / 16) le_rfl le_rfl (by norm_num))
example : False := floor_margin_fails (T := -3 / 16) (by norm_num)
  (floor_source_margin_half (1 / 100) 0 0 (13 / 16) le_rfl le_rfl (by norm_num))

example : False := balanced_margin_fails (T := 1501 / 24000) (by norm_num)
  (balanced_source_margin_descA 0 0 1 0 0 0 (13 / 16) le_rfl (by norm_num) le_rfl (by norm_num)
    (by rw [balancedRowCount_zero]; norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num))
example : False := balanced_margin_fails (T := -2999 / 48000) (by norm_num)
  (balanced_source_margin_descB 0 0 1 0 0 0 (13 / 16) le_rfl (by norm_num) le_rfl (by norm_num)
    (by rw [balancedRowCount_zero]; norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num))
example : False := balanced_margin_fails (T := -3 / 16) (by norm_num)
  (balanced_source_margin_half 0 0 1 0 0 0 (13 / 16) le_rfl (by norm_num) le_rfl (by norm_num)
    (by rw [balancedRowCount_zero]; norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num))

example : False := gram_power_fails (c := 1501 / 12000) (by norm_num)
  (ProbePhysical.source_gram_power_descA 2 0 (by norm_num))
example : False := gram_power_fails (c := -2999 / 24000) (by norm_num)
  (ProbePhysical.source_gram_power_descB 2 0 (by norm_num))

end Bridge.MarginWalls

end

end OAI

#print axioms OAI.Bridge.MarginWalls.high_margin_fails
#print axioms OAI.Bridge.MarginWalls.floor_margin_fails
#print axioms OAI.Bridge.MarginWalls.balanced_margin_fails
#print axioms OAI.Bridge.MarginWalls.gram_power_fails
