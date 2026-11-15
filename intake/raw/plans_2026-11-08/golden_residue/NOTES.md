# golden_residue — the residue of `ζ_{ℚ(√5)}` at `s = 1` is `2 log φ / √5`

Tom: "Yes, prove it" (after `knots_primes` §C: the golden orbit's local weight is exactly `1`).

**Status.** `GoldenResidue.lean` compiles at the pin (`lake env lean`, no errors, no warnings); 107 theorems, every
`#print axioms` line in `GoldenResidue.out` is `[propext, Classical.choice, Quot.sound]` or a subset. No `sorry`. Intake only:
nothing frozen, nothing in `dag/nodes.yaml`.

**Headline statements** (`χ₅` is the repository's `RH.Golden.chi5`, the character in `GoldenRH`):
- `dedekindZeta_eq`: `dedekindZeta K s = riemannZeta s * DirichletCharacter.LFunction chi5 s` for `1 < Re s`.
- `LFunction_chi5_one`: `DirichletCharacter.LFunction chi5 1 = 2 log φ / √5`.
- `residue`: `dedekindZeta_residue K = 2 log φ / √5`.

## The field
`K = QuadraticAlgebra ℚ 1 1` (Mathlib): `ℚ(ω)`, `ω² = 1 + ω`. A field because `x² = 1 + x` has no rational root
(`no_rat_root`, from `Real.goldenRatio_irrational`).

## What is proved, in order
| Theorem | Statement |
|---|---|
| `trace_eq`, `norm_eq` | `Tr(x) = 2 re + im`, `N(x) = re² + re·im − im²` |
| `isIntegral_iff` | `x` is integral over `ℤ` iff `re, im ∈ ℤ` (so `𝓞 K = ℤ[ω]`) |
| `nrRealPlaces_K`, `nrComplexPlaces_K`, `place_eq` | two real places `|σ₊|` (`ω ↦ φ`), `|σ₋|` (`ω ↦ ψ`), no complex place, no other place |
| `discr_K` | `discr K = 5`, from the basis `{1, ω}` (`bZ`) and the trace matrix `[[2,1],[1,3]]` |
| `classNumber_K` | `h = 1`, from Mathlib's Minkowski criterion `isPrincipalIdealRing_of_abs_discr_lt` (`5 < 16`) |
| `torsionOrder_K` | the roots of unity are `±1` (a real place exists) |
| `unit_eq` | every unit is `±φᵏ`: a unit with `1 ≤ σ₊ < φ` is `1` (`unit_eq_one_of_bounds`, from `|σ₊σ₋| = 1`, `σ₊ − σ₋ = b√5`, `σ₊ + σ₋ = 2a + b`) |
| `regulator_K` | `R = log φ`: `(φ)` generates the units mod torsion (`closure_sup_torsion`), so its regulator is `R` (Mathlib's `regOfFamily_div_regulator`), and that regulator is the `1 × 1` determinant `log σ₊(φ)` |
| `residue` | `dedekindZeta_residue K = 2 log φ / √5` |
| `tendsto_residue` | `(s − 1) ζ_K(s) → 2 log φ / √5` as `s → 1⁺` (Mathlib's class number formula with the terms above) |

`2 log φ / √5 = 0.430408940964…`.

## §2–§7: `ζ_{ℚ(√5)} = ζ · L(χ₅)` (Tom: "Yes, prove it")
Mathlib at the pin has no factorisation of a Dedekind zeta function and no splitting law for quadratic fields, so both are
proved here for `K`.
| Theorem | Statement |
|---|---|
| `eZ`, `red`, `eq_red` | `𝓞 K ≅ ℤ[ω]`; every ring hom `𝓞 K → ℤ/p` is `ω ↦ r` with `r² = 1 + r` |
| `absNorm_P`, `eq_P_of_absNorm`, `absNorm_of_mem` | the kernel of `ω ↦ r` has norm `p`; every maximal ideal of norm `p` is one; a maximal ideal over `p` has norm `p` or `p²` (then it is `(p)`) |
| `c_split`, `c_inert`, `c_ram` | the number `c(pᵏ)` of ideals of norm `pᵏ`: `k + 1` (two roots), `1` or `0` by the parity of `k` (no root), `1` (`p = 5`) |
| `c_mul` | `c(mn) = c(m) c(n)` for coprime `m, n` (`I ↦ (I + (m), I + (n))`, inverse `(J, J') ↦ J J'`) |
| `chi5_of_root` | for `p ≠ 5`: a root of `x² = 1 + x` mod `p` exists iff `χ₅(p) = 1`, else `χ₅(p) = −1` (quadratic reciprocity, `p = 2` directly) |
| `cAF_eq` | `c = 1 ⋆ χ₅` as arithmetic functions |
| `dedekindZeta_eq` | `ζ_K(s) = ζ(s) L(s, χ₅)`, `Re s > 1` |
| `LFunction_chi5_one` | `L(1, χ₅) = 2 log φ / √5`: `(s − 1) ζ_K(s) → 2 log φ / √5` (§1), `(s − 1) ζ(s) → 1`, `L(·, χ₅)` continuous at `1` |

## What it does not say
- `dedekindZeta_eq` is for `Re s > 1`, where the series converge. `GoldenRH` concerns `1/2 < Re s`; the identity there is
  Mathlib's continuation of the right-hand side, and this file says nothing about its zeros.
- Wired 2026-11-15 (`plans_2026-11-15/golden_door/GoldenDoor.lean`): `dedekindZeta_eq` and `LFunction_chi5_one` are applied by
  `goldenRH_iff_dedekind` (`GoldenRH` ⇔ the continuation of `(s − 1) ζ_K(s)` to `Re s > ½` has no zero; its value at `1` is the
  residue) and by the one-sided door `riemannHypothesis_of_oneSided_golden`.
- Bearing on `dag/ROUTES.md`: none of the 99 doors' hypotheses is discharged. `GoldenRH` concerns zeros of `ζ · L(χ₅)` in
  `1/2 < Re s`. This file computes the residue at `s = 1`, which says nothing about zeros.
- Prior work: no Lean proof of the regulator, class number or residue of `ℚ(√5)` was found in this repository (2026-11-08 search).
  The thesis states `log φ` is the regulator in prose (`thesis_other/THE_PICTURE_2026-09-06.md`). Whether it exists outside this
  repository was not checked.
