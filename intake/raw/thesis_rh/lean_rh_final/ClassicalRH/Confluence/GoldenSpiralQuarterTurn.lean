import ClassicalRH.Confluence.WedgeIdentity
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# `GoldenSpiralQuarterTurn` — the fold and the Wick are one quarter-turn, `G = φ·i`

`sage/61_golden_spiral_wick_euler.sage` (2026-07-01, verified there to floating
precision): the golden fold (`|z| ↦ φ|z|`) and the Wick rotation (`arg ↦ arg + π/2`)
are not two separate operations — they are ONE complex multiplication,
`G = φ·i = φ·e^{iπ/2}`. `G² = -φ²` is the half-turn (Euler's `e^{iπ} = -1`, read as
CPT, times the shell-ratio `φ²`); `G⁴ = φ⁴` is the full turn, reached in exactly
4 quarter-turns (trivial: `4 × π/2 = 2π`) — the same count as the framework's
`σ₁ = 4` (`CascadeHecke.sigma1`), independently the number of rungs the golden
cascade climbs (`04_substrate/chapter.md` §4.1.3b: `T_2,T_3,T_4,T_5` at
`{23,67,107,167}`). This file proves the algebra exactly, sibling to
`WickMagicGap.lean` (which proves `φ² − q = φ⁻¹` from the same golden minimal
polynomial); together they cover script 61's two identities.

Scope: this is the quarter-turn's ALGEBRA only (`WedgeIdentity`'s
`Real.goldenRatio_sq`, nothing else) — it does not touch the physical readings
script 61 and `proof.md` (2026-07-01) attach to it (`G²=CPT`, `G⁴=` the cascade's
4-fold closure, the prime-spiral `p^s=√p·e^{iγ log p}` reading of zeta zeros).
Those stay at `[identification]` tier in the source, as they already are there.
-/

namespace ClassicalRH.Confluence.GoldenSpiralQuarterTurn

local notation "φ" => Real.goldenRatio

open Complex

/-- **The golden-spiral generator.** `G = φ·i`: modulus `φ` (the fold), argument
`π/2` (the Wick rotation) — one complex number, not two operations. -/
noncomputable def G : ℂ := (φ : ℂ) * Complex.I

/-- **The fold**: `‖G‖ = φ`. -/
theorem norm_G : ‖G‖ = φ := by
  unfold G
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
  exact abs_of_pos Real.goldenRatio_pos

/-- **The Wick rotation**: `arg G = π/2`. -/
theorem arg_G : Complex.arg G = Real.pi / 2 := by
  unfold G
  rw [Complex.arg_real_mul Complex.I Real.goldenRatio_pos, Complex.arg_I]

/-- **The half-turn is `−φ²`** — Euler's `e^{iπ} = −1` (CPT) scaled by the golden
shell ratio `φ²`. Pure algebra: `(φi)² = φ²i² = −φ²`. -/
theorem G_sq : G ^ 2 = -((φ : ℂ) ^ 2) := by
  unfold G
  rw [mul_pow, Complex.I_sq]
  ring

/-- **The full turn is `φ⁴`**, reached in exactly 4 quarter-turns. -/
theorem G_pow_four : G ^ 4 = (φ : ℂ) ^ 4 := by
  have h : G ^ 4 = (G ^ 2) ^ 2 := by ring
  rw [h, G_sq]
  ring

/-- **Four quarter-turns close a full turn** (`4 · π/2 = 2π`) — the trivial
combinatorial fact underlying "`σ₁ = 4` folds per full turn": whatever integer
count the framework attaches to `σ₁`, a quarter-turn generator always closes
after exactly 4 applications. Stated for the record, not derived from `σ₁`
itself (that identification, `4 = CascadeHecke.sigma1 3`, is a separate,
number-theoretic fact — `sigma1 3 = 1 + 3 = 4` — not proved or assumed here). -/
theorem four_quarter_turns_eq_full_turn : (4 : ℝ) * (Real.pi / 2) = 2 * Real.pi := by
  ring

end ClassicalRH.Confluence.GoldenSpiralQuarterTurn
