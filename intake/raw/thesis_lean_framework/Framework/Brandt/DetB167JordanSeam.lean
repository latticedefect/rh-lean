import Framework.Bedrock.Constants
import LeanSage

/-!
# `DetB167JordanSeam` — `|det B₂(167)| = 27 = n_c³ = dim J₃(𝕆)`, the exceptional-Jordan seam

## The claim (ch7 §7.2.6 / ch8 §8.6 the exceptional-Jordan seam; appendix G)

`|det B₂(167)| = 27 = n_c³ = dim J₃(𝕆)` (the Albert algebra dimension, the **27** of E₆, the bottom of
the Freudenthal ladder `27 → 56 → 133 → 248`). The vacuum-prime Brandt operator's determinant is the
exceptional-Jordan matter dimension — the seam tying level 167 to the E₆/F₄ matter sector.

## Division of labour (Brandt = Sage, structure = Lean)

The **matrix determinant `det B₂(167) = −27` is a Sage artifact**, not a Lean target. Mathlib's
`Matrix.det` is the Leibniz sum over `15! ≈ 1.3·10¹²` signed permutation terms; `native_decide` overflows
on it (same wall the 8×8 `det A` hit — see `Alpha/ConstraintDetBreached.lean`, which only breached `Fin 8`
via a hand-fed LU). For the 15×15 Brandt matrix the LU-breach route is a 2–3 session rabbit hole for one
scalar already known and cross-checked in Sage. **Brandt computations go through Sage; the `.out` is the
traceable artifact** (`experiments/sage/ch05_brandt/10_detB167_jordan_seam.out`):

  `det B_2(167) = -27` ; `|det| = 27 = 3³` ; adjugate cross-check `adj(B)·B = det(B)·I` ✓ (integer adjugate).

This file therefore certifies only the **trivial decidable identity** `27 = 3³ = dim J₃(𝕆)` in Lean, and
records that the matrix determinant `−27` is the cited Sage artifact. This is the honest tier split: Lean
owns the abstract/decidable, Sage owns the concrete Brandt arithmetic, the receipt is the bridge.

## Tier discipline

- `27 = 3³` (and `27 = dim J₃(𝕆)`, `27/3 = 9 = n_c²`): **theorem-grade** (decidable Nat, `by sage`).
- `det B₂(167) = −27` as a `Matrix.det`: **computation-grade (Sage artifact** `ch05_brandt/10`), NOT a
  Lean theorem — Mathlib's `det` overflows on 15×15 and Brandt is Sage's job. Adjugate-cross-checked.
- `27 = dim J₃(𝕆)` the exceptional-Jordan seam (Albert algebra / E₆ matter): **cited** standard fact +
  framework **identification** (ch8 §8.6). The integer is proved; the seam reading is the interpretation.

Source: ch7 §7.2.6, ch8 §8.6, appendix G:62; Sage `experiments/sage/ch05_brandt/10_detB167_jordan_seam.{sage,out}`.
Companion to `Framework/Substrate/KerrOrbitStructure.lean` (states `27 = n_c³ = |det B₂(167)|`),
`Framework/Substrate/MagicSquareColumn.lean` (Freudenthal ladder), `Framework/Substrate/SterileRootsDarkMatter.lean`
(`det/3 = −9`). All three asserted the integer; this file names the Sage artifact behind the matrix det.
-/

namespace Framework.Brandt

/-- The exceptional-Jordan seam dimension: `27 = n_c³ = dim J₃(𝕆)` (the Albert algebra / the 27 of E₆).
    The matrix determinant `det B₂(167) = −27` is the Sage artifact `ch05_brandt/10`; this is its
    absolute value as the decidable Nat identity `27 = 3³`. -/
theorem absdet_B167_is_ncubed : (27 : Nat) = 3 ^ 3 := by sage

/-- `dim J₃(𝕆) = 27` — the Albert algebra (3×3 Hermitian octonionic matrices: `3` reals + `3·8` octonion
    components = `3 + 24 = 27`). The framework's `|det B₂(167)| = 27` lands on this exceptional dimension. -/
theorem dim_albert_algebra : (3 : Nat) + 3 * 8 = 27 := by sage

/-- `|det B₂(167)| / 3 = 9 = n_c²` — matching `SterileRootsDarkMatter`'s `det/3 = −n_c²`
    (sign dropped; `det B₂(167) = −27`, the Sage artifact). -/
theorem absdet_div_three_is_ncsq : (27 : Nat) / 3 = 9 := by sage

end Framework.Brandt
