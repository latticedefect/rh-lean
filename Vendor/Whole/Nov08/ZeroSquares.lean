-- VENDORED from intake/raw/plans_2026-11-08/level_three/ZeroSquares.lean@da9afa08 (whole file, sealed as it is; source sha256 205c2c1acf2b8e0b4b166087d37377b82b8dfbd63c70e173339ddb95bfe164a1): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib

/-!
# ZeroSquares: when the explicit formula is a sum of squares

Tom: "no margin exact indentities", "why can you try both in 30 seconds in lean".

The sealed `RH.P2M.ConnesRZ.spectral_star_square` writes Weil's distribution of `g ⋆ g*` as `Σ_ρ m(ρ) ĝ(ρ) conj ĝ(1 − ρ̄)` over the
critical zeros. A zero's term is `|ĝ(ρ)|²` when `Re ρ = ½` (`term_is_square`), and `1 − ρ̄ = ρ` holds exactly then
(`one_sub_conj_eq_iff`): the identity is a sum of squares, with no margin, exactly when every zero is on the line.

Intake (not built). Compile: `lake env lean intake/raw/plans_2026-11-08/level_three/ZeroSquares.lean`.
-/

namespace RH.LevelThree

/-- A zero's term `ĝ(ρ) · conj ĝ(1 − ρ̄)` is `|ĝ(ρ)|²` when `Re ρ = ½`. -/
theorem term_is_square {ρ : ℂ} (h : ρ.re = 1 / 2) (G : ℂ → ℂ) :
    G ρ * (starRingEnd ℂ) (G (1 - (starRingEnd ℂ) ρ)) = (Complex.normSq (G ρ) : ℂ) := by
  have e : 1 - (starRingEnd ℂ) ρ = ρ := by
    apply Complex.ext <;> simp [h] <;> norm_num
  rw [e, Complex.mul_conj]

/-- `1 − ρ̄ = ρ` exactly when `Re ρ = ½`. -/
theorem one_sub_conj_eq_iff (ρ : ℂ) : 1 - (starRingEnd ℂ) ρ = ρ ↔ ρ.re = 1 / 2 := by
  constructor
  · intro e
    have := congrArg Complex.re e
    simp at this
    linarith
  · intro h
    apply Complex.ext <;> simp [h] <;> norm_num

end RH.LevelThree
