import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum

/-!
# `CountingConstant` — the counting-formula reading and the lattice anatomy (115-R)

Formalizes the exact algebra behind `proof.md`'s "115-R LANDED" (2026-07-02):
January's γ₁ formula reconstructs as the Riemann–von Mangoldt smooth count with
the lattice constant replacing 7/8 — `N_c(T) = (T/2π)·ln(T/(2πe)) + c` with
`N_c(γ₁) = 1` (measured: T-dev 7.3e-10; the five-order error column digit for
digit). Kernel content here:

* `counting_at_one_iff` — the exact rearrangement: `N_c(T) = 1` iff
  `c = 1 + (T/2π)(1 − ln(T/2π))` — the counting formula and the c-space error
  column are the same statement (how the 115 audit's section D works).
* `correction_sum_exact` — January §8.5.3's exact fraction sum:
  `−1/7 + 1/84 + 1/5184 + 1/16128 = −18971/145152` over ℚ.
* `lattice_signature` — the common denominator `145152 = 7·12⁴`.
* `denominator_anatomy` — the four correction denominators over the lattice
  integers: `84 = 7·12`, `5184 = (12·6)²`, `16128 = 144·112` with `112 = 7·16`,
  and the base `96 = 2³·12`.

The γ₁-numerics (which real number the count hits 1 at) stay Sage-side
(receipt 115, section D); no zero of ζ is decorated into the kernel.
Statements fixed by the ledger; fillers may not alter them.
-/

namespace ClassicalRH.Confluence.CountingConstant

open Real

/-- **The counting formula and the c-column are one statement**: for `T > 0`,
`(T/2π)·ln(T/(2πe)) + c = 1  ↔  c = 1 + (T/2π)·(1 − ln(T/2π))`.
(`ln(T/(2πe)) = ln(T/2π) − 1` since `T/(2πe) = (T/2π)/e` and `ln e = 1`.) -/
theorem counting_at_one_iff (T c : ℝ) (hT : 0 < T) :
    (T / (2 * π)) * Real.log (T / (2 * π * Real.exp 1)) + c = 1 ↔
      c = 1 + (T / (2 * π)) * (1 - Real.log (T / (2 * π))) := by
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  have hTdiv : T / (2 * π) ≠ 0 := div_ne_zero hT.ne' h2pi
  have hexp : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hlog : Real.log (T / (2 * π * Real.exp 1)) = Real.log (T / (2 * π)) - 1 := by
    rw [← div_div, Real.log_div hTdiv hexp, Real.log_exp]
  rw [hlog]
  constructor <;> intro h <;> nlinarith [h]

/-- **January §8.5.3's exact fraction sum** (the four α-correction fractions):
`−1/7 + 1/84 + 1/5184 + 1/16128 = −18971/145152` over ℚ. -/
theorem correction_sum_exact :
    (-1 / 7 + 1 / 84 + 1 / 5184 + 1 / 16128 : ℚ) = -18971 / 145152 := by
  norm_num

/-- **The lattice signature**: the common denominator is `7·12⁴ = 145152`. -/
theorem lattice_signature : (7 : ℕ) * 12 ^ 4 = 145152 := by norm_num

/-- **The denominator anatomy** over the lattice integers `{7, 12, 6, 144, 16, 2}`:
`84 = 7·12`, `5184 = (12·6)²`, `16128 = 144·112`, `112 = 7·16`, `96 = 2³·12`. -/
theorem denominator_anatomy :
    (84 : ℕ) = 7 * 12 ∧ (5184 : ℕ) = (12 * 6) ^ 2 ∧
      (16128 : ℕ) = 144 * 112 ∧ (112 : ℕ) = 7 * 16 ∧ (96 : ℕ) = 2 ^ 3 * 12 := by
  norm_num

end ClassicalRH.Confluence.CountingConstant
