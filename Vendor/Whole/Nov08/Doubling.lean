-- VENDORED from intake/raw/plans_2026-11-08/doubling/Doubling.lean@9aa77e72 (whole file, sealed as it is; source sha256 f5f8882418c64f2f1f851f0141a8b09deb787e4defcc176ef2432cae534fccd6): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_Triangle_FoldOrbits
import Theorems.Thm_RH_FoldOrbits_rungDefinite_of_gt_four
import Theorems.Thm_RH_FoldOrbits_not_rungDefinite_twelve_add
import Theorems.Thm_RH_FoldOrbits_rungDefinite_four

/-!
# Doubling: the Cayley–Dickson step `D ↦ 2D` on the fold rungs

Tom: "cayley and e8 is not well explored or reasreched", "sure".

The Cayley–Dickson dimensions `1, 2, 4, 8, 16` are rungs: `rungM 4 = ζ(w)ζ(w − 1)` (Jacobi's four squares, ℍ), `rungM 8 = ζ(w)ζ(w − 3)`
(the E8 theta `E₄`, the octavians), `rungM 16 = ζ(w)ζ(w − 7)` (`E₄²`), `rungM 2 = ζ(w)²` (corner: the critical line). This file tests
the doubling `D ↦ 2D`, with `w ↦ 2w` on the corners.

* **The doubling respects the fold.** `w ↦ 2w` carries rung `D`'s corner line `Re w = D/4` onto rung `2D`'s (`double_corner_point`),
  and conjugates the flips: `σ_{2D}(2w) = 2σ_D(w)` (`rungRefl_double`).
* **The doubling sends every open rung to a definite one.** For `2 < D ≤ 4`, rung `2D` is definite (`double_open_definite`), so
  the doubled corner never vanishes, whatever rung `D` does (`doubled_corner_ne`). The reason: both doubled factors leave the
  critical strip, `Re(2w) = D/2 > 1` and `Re(2w − D + 1) = 1 − D/2 < 0` (`doubled_corner_re`).
* **Definiteness has no doubling law and no halving law.** `6` is definite and its double `12` is not (`no_doubling_law`); `24` is
  definite and its half `12` is not (`no_halving_law`). The open rung `3` doubles to `6` (definite) and again to `12` (not)
  (`three_doubles`). The halving chain of the division algebras `8 → 4 → 2` (𝕆, ℍ, ℂ) has corners `Re = 2, 1, ½`; rungs `8` and
  `4` are definite (`cayleyDickson_chain`). The open rungs `(2, 4)` lie strictly between ℍ and ℂ, where the chain has no member.

Intake (not built). Compile: `lake env lean intake/raw/plans_2026-11-08/doubling/Doubling.lean`.
-/

open Complex

namespace RH.Doubling

open RH.FoldOrbits

/-- A rung `E > 4` below `12` is definite. -/
theorem rungDefinite_of_four_lt_lt_twelve {E : ℝ} (h4 : 4 < E) (h12 : E < 12) : RungDefinite E :=
  rungDefinite_of_gt_four h4 fun n hn => by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith

/-- **`w ↦ 2w` carries rung `D`'s corner point `D/4 + it` to rung `2D`'s corner point `2D/4 + 2it`.** -/
theorem double_corner_point (D t : ℝ) :
    2 * ((D : ℂ) / 4 + t * I) = ((2 * D : ℝ) : ℂ) / 4 + ((2 * t : ℝ) : ℂ) * I := by
  push_cast; ring

/-- **The doubling conjugates the fold flips**: `σ_{2D}(2w) = 2 σ_D(w)`, with `σ_D(w) = D/2 − w`. -/
theorem rungRefl_double (D : ℝ) (w : ℂ) : rungRefl (2 * D) (2 * w) = 2 * rungRefl D w := by
  unfold rungRefl; push_cast; ring

/-- **The doubling sends every open rung to a definite rung**: for `2 < D ≤ 4`, rung `2D` is definite. -/
theorem double_open_definite {D : ℝ} (h2 : 2 < D) (h4 : D ≤ 4) : RungDefinite (2 * D) :=
  rungDefinite_of_four_lt_lt_twelve (by linarith) (by linarith)

/-- **The doubled corner never vanishes**: for `2 < D ≤ 4` and every `t`, `M_{2D}(2(D/4 + it)) ≠ 0`, with no hypothesis on rung `D`. -/
theorem doubled_corner_ne {D : ℝ} (h2 : 2 < D) (h4 : D ≤ 4) (t : ℝ) :
    rungM (2 * D) (2 * ((D : ℂ) / 4 + t * I)) ≠ 0 := by
  rw [double_corner_point]
  exact double_open_definite h2 h4 (2 * t)

/-- **Both doubled factors leave the critical strip**: at `w = D/4 + it`, `M_{2D}(2w) = ζ(2w) ζ(2w − D + 1)` with
`Re(2w) = D/2` and `Re(2w − D + 1) = 1 − D/2`; for `2 < D ≤ 4` the first is `> 1` and the second `< 0`. -/
theorem doubled_corner_re {D : ℝ} (h2 : 2 < D) (t : ℝ) :
    rungM (2 * D) (2 * ((D : ℂ) / 4 + t * I)) =
        riemannZeta (2 * ((D : ℂ) / 4 + t * I)) * riemannZeta (2 * ((D : ℂ) / 4 + t * I) - D + 1) ∧
      (2 * ((D : ℂ) / 4 + t * I)).re = D / 2 ∧ 1 < D / 2 ∧
      (2 * ((D : ℂ) / 4 + t * I) - D + 1).re = 1 - D / 2 ∧ 1 - D / 2 < 0 := by
  refine ⟨?_, by simp; ring, by linarith, by simp; ring, by linarith⟩
  unfold rungM; push_cast; ring_nf

/-- **No doubling law**: rung `6` is definite and rung `12 = 2 · 6` is not. -/
theorem no_doubling_law : RungDefinite 6 ∧ ¬ RungDefinite (2 * 6) :=
  ⟨rungDefinite_of_four_lt_lt_twelve (by norm_num) (by norm_num),
    by rw [show (2 : ℝ) * 6 = 12 by norm_num]; simpa using not_rungDefinite_twelve_add 0⟩

/-- **No halving law**: rung `24` is definite and rung `12 = 24 / 2` is not; so `RungDefinite (2D) → RungDefinite D` fails at
`D = 12`. -/
theorem no_halving_law : RungDefinite (2 * 12) ∧ ¬ RungDefinite 12 := by
  refine ⟨rungDefinite_of_gt_four (by norm_num) fun n hn => ?_, by simpa using not_rungDefinite_twelve_add 0⟩
  have h : (n : ℝ) = 3 / 2 := by linarith
  have h1 : (n : ℝ) ≤ 1 ∨ 2 ≤ (n : ℝ) := by
    rcases Nat.lt_or_ge n 2 with h' | h'
    · left; exact_mod_cast Nat.lt_succ_iff.mp h'
    · right; exact_mod_cast h'
  rcases h1 with h1 | h1 <;> linarith

/-- **The open rung `3` doubles to `6` (definite) and again to `12` (not definite).** -/
theorem three_doubles : RungDefinite (2 * 3) ∧ ¬ RungDefinite (2 * (2 * 3)) :=
  ⟨rungDefinite_of_four_lt_lt_twelve (by norm_num) (by norm_num),
    by rw [show (2 : ℝ) * (2 * 3) = 12 by norm_num]; simpa using not_rungDefinite_twelve_add 0⟩

/-- **The division-algebra chain `8 → 4 → 2` (𝕆, ℍ, ℂ)**: the corners are `Re w = 2, 1, ½`, and rungs `8` and `4` are definite. -/
theorem cayleyDickson_chain :
    (8 : ℝ) / 4 = 2 ∧ (4 : ℝ) / 4 = 1 ∧ (2 : ℝ) / 4 = 1 / 2 ∧ RungDefinite 8 ∧ RungDefinite 4 :=
  ⟨by norm_num, by norm_num, by norm_num, rungDefinite_of_four_lt_lt_twelve (by norm_num) (by norm_num), rungDefinite_four⟩

end RH.Doubling
