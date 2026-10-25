import Framework.Bedrock.Constants
import LeanSage

/-!
# `MagicSquareColumn` — the seam climbs the (·, 𝕆) right column of the Magic Square

## What this file certifies

Chapter 7 §7.2.6 establishes the **exceptional-Jordan seam**: the chain
`G₂ → F₄ → E₆ → E₇ → E₈` is built from one Albert algebra `J₃(𝕆)`, and three of its
rungs reach the Brandt mass spine level-167-exclusively (`|det B₂(167)| = 27 = dim J₃(𝕆)`,
`N_{B₆} − β₀ = 133 = dim E₇`, `D₄ + rank E₈ = 248 = dim E₈`). Old-thesis Chapter 5 §5.5
adds the *structural positioning* this file ports: that chain is exactly the **right
column of the Freudenthal–Tits Magic Square** (Freudenthal 1954, Tits 1966), the column
with `𝕆` fixed on the right and `K ∈ {ℝ, ℂ, ℍ, 𝕆}` varying on the left:

  `(ℝ, 𝕆) = Der(J₃(𝕆)) = F₄`   (dim 52)
  `(ℂ, 𝕆) = str₀(J₃(𝕆)) = E₆`  (dim 78)
  `(ℍ, 𝕆) = conf(J₃(𝕆)) = E₇`  (dim 133)
  `(𝕆, 𝕆) = qconf(J₃(𝕆)) = E₈` (dim 248)

with `G₂ = Der(𝕆)` (dim 14) sitting below as the octonion automorphisms. The framework's
three "reach-through" Brandt identities are three spectral readings of this one column,
climbed by an explicit arithmetic anchor `B₂(167)`.

Two further classical structures attach the column to the framework's dimension ladder:

- **Cayley–Dickson tower.** `ℝ → ℂ → ℍ → 𝕆` have dimensions `{1, 2, 4, 8} = {1, σ₁^(b),
  σ₁, rank E₈}`. **Hurwitz's theorem** (only these four are normed division algebras; the
  sedenions have zero divisors) is the *upper* dimension-forcer matching the framework's
  `rank E₈ = 8` ceiling — the framework caps at `d = 8` for the same reason Cayley–Dickson
  caps at `𝕆` (the `d = 8` cap is treated in Chapter 4).
- **McKay correspondence.** The binary polyhedral groups dual to `{E₆, E₇, E₈}` have
  orders `{|2T|, |2O|, |2I|} = {24, 48, 120}`, and each is a framework constant:
  `24 = 2·Z_A` (binary tetrahedral, dual `E₆`), `48 = |Φ(F₄)|` (binary octahedral, dual
  `E₇`), `120 = Σ mᵢ(E₈)` (binary icosahedral, dual `E₈`, the sum of the E₈ Coxeter
  exponents). The framework's coordination/frustration constants `{24, 48, 120}` are this
  McKay correspondence read at the binary-polyhedral level.

The Freudenthal ladder of dimensions on `J₃(𝕆)` itself is `27 → 56 → 133 → 248`
(`dim J₃(𝕆)` / Freudenthal triple system = `E₇`-minuscule `56` / `conf = 𝔢₇` / `qconf =
𝔢₈`); `27 = n_c³ = |det B₂(167)|` and `56 = rank E₈ · b = 8·7`.

## Tier discipline

- The Lie/Jordan dimensions and the McKay/Cayley-Dickson integer identities below:
  **theorem-grade** (`decide`; the dims are standard, asserted here with their framework
  readings).
- The Magic-Square *positioning* and the `B₂(167)`-as-arithmetic-anchor reading:
  **identification-grade** — this adds no new physics (Chapter 8 §8.2 prose), it situates
  the framework's seam inside the octonionic-Standard-Model literature (Boyle 2020,
  Furey 2018, Chester–Marrani–Rios 2023).

## Source pointers

- `thesis/chapters/ch5_predictions.md` §5.5 ("Structural positioning — the seam climbs
  the (·, 𝕆) right column of the Freudenthal–Tits Magic Square"; the Cayley–Dickson /
  Hurwitz / McKay subsection).
- Classical: Freudenthal (1954); Tits (1966); Springer–Veldkamp (2000); McKay (1980).
- Destination: thesis_final Chapter 8 §8.2.

## Cross-references

- `Framework/Substrate/E8DecompositionF4G2.lean` — `dimE8 = 248`, `dimF4 = 52`,
  `dimG2 = 14` (reused here); `248 = 52 + 14 + 26·7`.
- `Framework/Brandt/CoxeterFrobenius.lean` — the E₈ Coxeter exponents whose sum is 120.
- `Framework/Cascade/LeechKissing.lean` — `196560 = 240·7·9·13` (the matter/gauge split).
-/

namespace Framework.Substrate

open Framework.Constants

abbrev dimE6 : ℕ := dim_E6
abbrev dimE7 : ℕ := 133
abbrev dimE8 : ℕ := 248

/-- The right column of the Freudenthal–Tits Magic Square (`𝕆` fixed):
    `[F₄, E₆, E₇, E₈] = [52, 78, 133, 248]`. -/
theorem magic_square_right_column : [dim_F4, dimE6, dimE7, dimE8] = [52, 78, 133, 248] := by
  decide

/-- `G₂ = Der(𝕆)` (dim 14) sits below the column as the octonion automorphisms. -/
theorem g2_below_column : dim_G2 = 14 := by sage

/-- The Freudenthal dimension ladder on `J₃(𝕆)`: `27 → 56 → 133 → 248`. -/
theorem freudenthal_ladder : [27, 56, dimE7, dimE8] = [27, 56, 133, 248] := by decide

/-- `27 = n_c³ = |det B₂(167)|` (the bottom of the Freudenthal ladder = the seam anchor). -/
theorem jordan_dim_27 : (27 : Nat) = 3 ^ 3 := by sage

/-- `56 = rank E₈ · b = 8 · 7` (the Freudenthal triple system / `E₇`-minuscule dim). -/
theorem fts_dim_56 : (56 : Nat) = 8 * 7 := by sage

/-- The Cayley–Dickson tower `ℝ → ℂ → ℍ → 𝕆` has dims `{1, 2, 4, 8} =
    {1, σ₁^(b), σ₁, rank E₈}`; Hurwitz caps at `8 = 2³ = rank E₈`. -/
theorem cayley_dickson_dims : [1, 2, 4, 8] = [1, 2, 4, 2 ^ 3] := by decide

/-- McKay binary polyhedral orders dual to `{E₆, E₇, E₈}`:
    `{|2T|, |2O|, |2I|} = {24, 48, 120}`. -/
theorem mckay_binary_polyhedral : [24, 48, 120] = [2 * 12, 48, 120] := by decide

/-- `120 = Σ mᵢ(E₈)` — the binary-icosahedral order is the sum of the E₈ Coxeter
    exponents `{1,7,11,13,17,19,23,29}`. -/
theorem mckay_120_is_e8_exponent_sum :
    1 + 7 + 11 + 13 + 17 + 19 + 23 + 29 = 120 := by sage

/-- `48 = |Φ(F₄)| = |2O|` (binary octahedral, dual `E₇`); `24 = 2·Z_A = |2T|`
    (binary tetrahedral, dual `E₆`). -/
theorem mckay_framework_readings : (48 : Nat) = 2 * 24 ∧ (24 : Nat) = 2 * 12 := by decide

end Framework.Substrate
