# golden_residue — the residue of `ζ_{ℚ(√5)}` at `s = 1` is `2 log φ / √5`

Tom: "Yes, prove it" (after `knots_primes` §C: the golden orbit's local weight is exactly `1`).

**Status.** `GoldenResidue.lean` compiles at the pin (`lake env lean`, no errors, no warnings); 49 theorems, every
`#print axioms` line in `GoldenResidue.out` is `[propext, Classical.choice, Quot.sound]` or a subset. No `sorry`. Intake only:
nothing frozen, nothing in `dag/nodes.yaml`.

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

## What it does not say
- Mathlib at the pin has no factorisation `ζ_{ℚ(√5)} = ζ · L(χ₅)`. So `residue` is about `dedekindZeta K`. The value
  `L(1, χ₅) = 2 log φ / √5` (the pole of `ζ · L(χ₅)`, the function of `GoldenRH`) follows from it classically. That step is not
  in Lean.
- Bearing on `dag/ROUTES.md`: none of the 99 doors' hypotheses is discharged. `GoldenRH` concerns zeros of `ζ · L(χ₅)` in
  `1/2 < Re s`. This file computes the residue at `s = 1`, which says nothing about zeros.
- Prior work: no Lean proof of the regulator, class number or residue of `ℚ(√5)` was found in this repository (2026-11-08 search).
  The thesis states `log φ` is the regulator in prose (`thesis_other/THE_PICTURE_2026-09-06.md`). Whether it exists outside this
  repository was not checked.
