import Framework.Bedrock.Constants
import LeanSage
import Mathlib.Data.Nat.Prime.Basic

/-!
# `SpectralIndex` — the inflationary scalar spectral index `n_s = 27/28`

## The claim (Chapter 12 §12.5.1)

The framework gives the scalar spectral index of primordial perturbations as a single
framework-integer rational:

  `n_s = 1 − 1/28 = 27/28 = 0.9643`   vs Planck `0.9649 ± 0.0042` (**0.14σ**),

with the denominator `28 = dim SO(8) = σ₁·b = 4·7` (the same `28` as the binary-tetrahedral
shell / `dim SO(8)`). Together with the tensor-to-scalar ratio `r = S²/n_c⁶ = 25/729`
(Chapter 13 §13.5), the two inflationary observables are framework-integer rationals.

Source: old `thesis/chapters/ch4_universe.md` §4.1 (L64); was missing from `thesis_final`
until a 2026-05-28 coverage grep — landed here.

## Tier discipline

- `28 = dim SO(8) = σ₁·b`, `n_s = 27/28`: **theorem-grade** (decidable integer facts).
- "`n_s` IS the inflationary tilt": **computation-grade** (0.14σ vs Planck, a postdiction).

## Cross-references

- `Framework/Cascade/ThermalShellDepth.lean` — the other Ch12 cosmology framework-rationals.
-/

namespace Framework.Cascade

/-- `dim SO(8) = C(8,2) = 8·7/2 = 28` — the spectral-index denominator. -/
theorem so8_dim : 8 * 7 / 2 = 28 := by sage

/-- The denominator factors as `σ₁·b = 4·7 = 28` (Brandt trace × frustration). -/
theorem spectral_index_denominator : 4 * 7 = 28 := by sage

/-- **`n_s = 1 − 1/28 = 27/28`**: the numerator is `28 − 1 = 27`. -/
theorem spectral_index_numerator : 28 - 1 = 27 := by sage

end Framework.Cascade
