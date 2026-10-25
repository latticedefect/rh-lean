import Framework.Bedrock.Constants
import LeanSage

/-!
# `SterileRootsDarkMatter` — dark matter from the 40 sterile E₈ roots,
#  the Einstein-deflection factor of 2, and the cross-level determinant table

## The claim (ch3 §3.5)

**(A) Dark matter = the 40 sterile E₈ roots.** Of the 240 `E₈` roots in `ℝ⁸`, exactly
40 have zero projection onto the `d = 3` spatial coordinates; they form the `D₅ = SO(10)`
root system in the internal coordinates 3–7 (`|Φ(D₅)| = 2·5·4 = 40`). The `C₃`-fixed
(colour-neutral) 72 roots decompose as `72 = 40 + 16 + 16` (`D₅` roots + chiral spinor
`S⁺` + anti-chiral `S⁻`). The dark:baryon abundance ratio is

  `Ω_DM/Ω_b = dim(S⁺)/n_c = 16/3 = 5.333`  (Planck `5.36 ± 0.05`, `0.5σ`).

**(B) Einstein light deflection — the factor of 2.** Two framework routes both give 2:
the FCC incompressibility (Poisson ratio `ν = 1/(d−1) = 1/2` at `d = 3`), and the
time-photon sector doubling `38 = 19 + 19 = m₆ + m₆` (`C₃` "in-none" roots split into
19 forward-time + 19 backward-time states, gravity coupling to both).

**(C) The cross-level determinant table.** `det B₂(197) = 156 = #E₁₉₇(𝔽₁₆₇) = Z_A · N₊`
(the electron-level determinant equals the point count selecting the alpha level), and
`det B₂(p)/3` over the four framework levels gives `{−9, 52, 19, 16} = {−n_c², dim F₄,
m₆, σ₁²}`, spanning distinct `E₈` sectors. (Sage-verified: `BrandtModule(p).hecke_matrix(2).det()`
returns `{−27, 156, 57, 48}` at `p ∈ {167, 197, 263, 349}`.)

This file certifies the integer arithmetic. The physics ("the 40 sterile roots ARE dark
matter", "gravity bends light by 2× because the FCC is incompressible / the photon
sector is time-doubled") is identification-grade; the root counts, couplings, and
determinant values are computation-grade (Sage); the arithmetic below is theorem-grade
decidable `Nat`.

## Why this matters for the framework

The 40-sterile-root reading upgrades Chapter 12's earlier vague "dark-matter ratio from
Brandt determinants" to a concrete, falsifiable mechanism: dark matter gravitates
identically to ordinary matter (MICROSCOPE-consistent), has structurally zero EM/strong
coupling (direct-detection null predicted), and has abundance `16/3` from the `SO(10)`
half-spinor over the colour count. The same 40 roots are the SM field-content `D₅` sector
of Chapter 10 §10.2 — matter and dark matter are two sectors of one `E₈` root system.

## Tier discipline

- `2·5·4 = 40`, `40+16+16 = 72`, `16 = 2⁴`, `16 = 4²`, `38 = 19+19`, `3−1 = 2`,
  `156 = 12·13`, the `det/3` quotients: **theorem-grade** (decidable `Nat`).
- the 40-root count, the five couplings, the `det B₂(p)` values: **computation-grade**
  (Sage scripts 75/76/80/81/82/84; `BrandtModule.det`).
- "the 40 sterile roots ARE dark matter", "deflection factor 2 from incompressibility":
  **identification-grade**.

## Source pointers

- `thesis/chapters/ch3_forces.md` §3.5 (lines 1051–1079): dark matter from sterile `E₈`
  roots, the five properties, `Ω_DM/Ω_b = 16/3`; (lines 1051–1059) the Einstein
  deflection factor of 2; (lines 984–997) the cross-level determinant identity + table.
- `paper_gold/verification/{75_e8_color_deep, 76, 80, 81, 82_cross_sector_adjacency,
  84_equivalence_principle_complete}.sage` — the 40-root count and the five couplings.

## Cross-references

- `Framework/Brandt/E8ColorDecomposition.lean` — `240 = 72 + 6 + 162`; the 40 sit in the
  neutral 72.
- `Framework/Brandt/PMNSAngle.lean` — `sin²θ₁₂ = 48/156 = 4/13`; the same `det B₂(197) =
  156` and `det B₂(349) = 48` appear here in the cross-level table.
- `Framework/Substrate/E8DecompositionF4G2.lean` — `det/3 = 52 = dim F₄` at level 197.
-/

namespace Framework.Substrate

/-! ### (A) Dark matter — the 40 sterile roots -/

/-- **`|Φ(D₅)| = 2·5·4 = 40`** — the `D₅ = SO(10)` root count; the 40 sterile `E₈` roots
    with zero spatial projection form this root system in internal coordinates 3–7. -/
theorem d5_root_count : (2 : Nat) * 5 * 4 = 40 := by sage

/-- **The neutral sector `72 = 40 + 16 + 16`** — the `C₃`-fixed roots as `D₅` roots plus
    the chiral spinor `S⁺` and anti-chiral `S⁻`. -/
theorem neutral_sector_decomposition : (40 : Nat) + 16 + 16 = 72 := by sage

/-- **`dim S⁺(D₅) = 16 = 2⁴`** — the `SO(10)` half-spinor dimension, the dark-matter
    abundance numerator (`Ω_DM/Ω_b = 16/n_c = 16/3`). -/
theorem so10_half_spinor_dim : (16 : Nat) = 2 ^ 4 := by sage

/-- **`16 = σ₁² = 4²`** — the internal Gram eigenvalue of the `D₅` roots is the maximum
    of any sector (property 4: dark matter lives deepest in the internal space). -/
theorem internal_gram_maximal : (16 : Nat) = 4 ^ 2 := by sage

/-! ### (B) The Einstein-deflection factor of 2 -/

/-- **Time-photon doubling `38 = m₆ + m₆ = 19 + 19`** — the `C₃` "in-none" roots split
    into 19 forward-time + 19 backward-time states; gravity couples to both, giving the
    Einstein deflection factor of 2. -/
theorem deflection_time_photon_doubling : (19 : Nat) + 19 = 38 := by sage

/-- **Poisson ratio `ν = 1/(d−1) = 1/2` at `d = 3`** — FCC incompressibility, the second
    route to the deflection factor of 2. Stated as the denominator `d − 1 = 2`. -/
theorem poisson_incompressible_denominator : (3 : Nat) - 1 = 2 := by sage

/-! ### (C) The cross-level determinant table -/

/-- **`det B₂(197) = 156 = Z_A · N₊ = 12 · 13`** — the electron-level Brandt determinant
    equals the FCC kissing number times the Atkin-Lehner bosonic count, equivalently
    `#E₁₉₇(𝔽₁₆₇)`, the point count selecting the alpha level. -/
theorem cross_level_det_197 : (156 : Nat) = 12 * 13 := by sage

/-- **`det B₂(167)/3 = −9 = −n_c²`** (stated on absolute value: `27/3 = 9 = 3²`). -/
theorem det_over_three_167 : (27 : Nat) / 3 = 3 ^ 2 := by sage

/-- **`det B₂(197)/3 = 52 = dim F₄`** — the `F₄` adjoint dimension. -/
theorem det_over_three_197 : (156 : Nat) / 3 = 52 := by sage

/-- **`det B₂(263)/3 = 19 = m₆`** — the Frobenius Coxeter exponent. -/
theorem det_over_three_263 : (57 : Nat) / 3 = 19 := by sage

/-- **`det B₂(349)/3 = 16 = σ₁² = P₃`** — the `G₂` quadratic / cuspidal determinant. -/
theorem det_over_three_349 : (48 : Nat) / 3 = 16 := by sage

end Framework.Substrate
