import Framework.Bedrock.Constants
import LeanSage

/-!
# `CellAmplitudeAnchors` — integer anchors of the "cell = elementary particle" section

## The claim

The substrate's "cell = extremal Kerr = elementary particle" reading (Chapter 4 §4.1.8)
rests on a 2014–2020 scattering-amplitudes program (Arkani-Hamed-Huang-Huang 2017;
Arkani-Hamed-Huang-O'Connell 2020; Guevara-Ochirov-Vines 2018; Kosower-Maybee-O'Connell
2018; Monteiro-O'Connell-White 2014). Most of that content is theorem-cited or
identification-grade. Two pieces have a clean integer anchor, certified here.

## The two anchors

1. **Structure-factor isotropy.** Summing the spin exponentiation `e^{q·α/m}` over the 240
   E₈ root channels (the framework lattice's version of the GOV 2018 / AHO 2020
   exponentiation), the linear term vanishes by root balance (`∑α = 0`) and the quadratic
   term is isotropic with coefficient

     `|Φ(E₈)| / rank(E₈) = 240 / 8 = 30 = h(E₈)`,

   the E₈ Coxeter number. This is the algebraic origin of emergent Lorentz isotropy at long
   wavelengths: the Coxeter number governs the direction-independence of primon
   interactions. Certified as `240 / 8 = 30`.

2. **Double-copy gravity depth.** The classical double copy `√Kerr → Kerr` (Monteiro-
   O'Connell-White 2014; AHO 2020) squares the null vector `k_μ → k_μ k_ν`, equivalently
   doubles the rapidity `w → 2w`. In the framework this doubles the Planck depth: the gauge
   coupling lives at electron depth `n_e = 107`, the gravitational coupling at `2 n_e =
   214` (the exponent of `α_G ∼ φ^{-214}`, Chapter 12). Certified as `2 · 107 = 214`.

## Tier discipline

- The amplitude results themselves (AHH/AHO/GOV/KMOC/MOW): **theorem-grade**, cited, not
  re-proved here.
- "Cell = extremal Kerr = elementary particle": **identification-grade** (docstring, no
  manufactured theorem).
- The two integer identities `240/8 = 30` and `2·107 = 214`: **theorem-grade** (decidable
  `Nat`; this file's `by sage`).

## Source pointers

- `thesis/chapters/ch1_vacuum_part1.md` §1.1 (External support; Kerr-Schild; primon gas).
- `thesis_final/04_substrate_kerr_jitterbug/chapter.md` §4.1.8.
- Arkani-Hamed-Huang-Huang 2017 (arXiv:1709.04891); Arkani-Hamed-Huang-O'Connell 2020
  (arXiv:1906.10100); Guevara-Ochirov-Vines 2018 (arXiv:1812.06895); Monteiro-O'Connell-
  White 2014 (arXiv:1410.0239).

## Cross-references

- `Framework/Cascade/LeechKissing.lean` — `|Φ(E₈)| = 240`.
- `Framework/Substrate/E8CoxeterExponents.lean` — E₈ exponents (Coxeter number context).
- `Framework/Cascade/GoldenSpectrumGravity.lean` — `α_G = φ^{-214}·25/27` (the `214` here).
- `Framework/Substrate/KerrOrbitStructure.lean` — the cell's BPT orbit scaffold.
-/

namespace Framework.Substrate

/-- **The E₈ structure-factor quadratic coefficient is `h(E₈) = 30`.** Summing the spin
    exponentiation over the 240 E₈ roots, the isotropic `|q|²` coefficient is
    `|Φ(E₈)|/rank(E₈) = 240/8 = 30` — the E₈ Coxeter number, the algebraic origin of
    emergent Lorentz isotropy. -/
theorem structure_factor_isotropy : 240 / 8 = 30 := by sage

/-- The same coefficient as a product: `240 = 8 · 30 = rank(E₈) · h(E₈)`. -/
theorem root_count_eq_rank_times_coxeter : 240 = 8 * 30 := by sage

/-- **The double-copy gravity depth is `2 n_e = 214`.** The classical double copy
    `√Kerr → Kerr` doubles the rapidity (`w → 2w`), doubling the electron Planck depth
    `n_e = 107` to the gravitational depth `2·107 = 214` (the exponent of `α_G ∼ φ^{-214}`). -/
theorem double_copy_gravity_depth : 2 * 107 = 214 := by sage

end Framework.Substrate
