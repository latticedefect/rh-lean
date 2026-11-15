# For Seth: your V319 shell count, `240·σ₃(n)`, is already proved on our side

Read against `seth-schultz/lattice-collab`, branch `seth-gh-2026-10-31` @ `0d9c598d` (V319 U1 and U3 present), 2026-11-15.

## The result

Your scope (`research/candidates/v319-e8-shell-count/SCOPE.md` §1) gives the target in coefficient form. That form compiles
on our side, with your `VecZ` and `latticeN` copied verbatim (`OctavianTypes.lean:5`, `LatticeIntegral.lean:7-30`):

```lean
theorem card_latticeN_eq_240_sigma3 (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {c : VecZ // latticeN c = (n : ℤ)} = 240 * ArithmeticFunction.sigma 3 n
```

Axioms: `[propext, Classical.choice, Quot.sound]`. No `sorry`, no `native_decide`.

## How it is proved

We already had the count for the standard E8 form, with `E₈` Mathlib's `CartanMatrix.E₈`:

```lean
def Qi (v : Fin 8 → ℤ) : ℤ := v ⬝ᵥ (E₈ *ᵥ v)
noncomputable def rE8 (m : ℕ) : ℕ := Nat.card {v : Fin 8 → ℤ // Qi v = 2 * (m : ℤ)}
theorem rE8_eq (n : ℕ) (hn : 1 ≤ n) : rE8 n = 240 * ArithmeticFunction.sigma 3 n
```

It comes from the lattice theta function `Θ(τ) = Σ_{v ∈ ℤ⁸} exp(πiτ·Qi v)` built as a `ModularForm 𝒮ℒ 4` and proved equal
to `E₄` (`dim M₄ = 1`). So it covers your units U2 and U4–U7 in one piece, by a lattice sum rather than `θ₂⁸ + θ₃⁸ + θ₄⁸`.

Your form is the same form in another basis. With `c = R v`:

```
R = [  0   0   0   0   0   0   1  -2 ]      R⁻¹ = [ 1  2  -5   3  0  -2  2  2 ]
    [  0  -2   0   2  -2   1   0   0 ]            [ 2  2  -6   6  1  -2  4  1 ]
    [  3   1  -1   0  -1   0   0   0 ]            [ 2  4 -10   6  1  -4  4  4 ]
    [ 12   7  -3  -4  -1   0  -1   0 ]            [ 4  5 -14  13  1  -5  8  4 ]
    [ -2   0   1   0   0   0   0   0 ]            [ 3  4 -12   9  0  -4  6  3 ]
    [-48 -29  12  17   3   1   3   0 ]            [ 2  3  -8   4  0  -2  4  0 ]
    [-30 -18   7  11   2   0   2   1 ]            [ 1  2  -4  -2  0  -2  2  0 ]
    [-28 -17   7  10   2   0   2   0 ]            [ 0  1  -2  -1  0  -1  1  0 ]
```

`2 · latticeN (R v) = Qi v` for every `v ∈ ℤ⁸` (that is, `Rᵀ · octG · R = E₈`), and `R`, `R⁻¹` are inverse integer maps.
Lean checks all three by `ring`. The columns of `R` are a simple-root system of your lattice in the Cartan numbering, found
by enumerating your 240 norm-1 vectors; the search is not part of the proof. The bijection `v ↦ R v` then carries
`{v // Qi v = 2n}` onto `{c // latticeN c = n}`.

## The finish on your side (not compiled by us)

The set in the theorem is your `V171.CoefficientShell n`, and your `V171.coefficientShellEquiv n` (`ShellFrame.lean:30`)
carries it to `ShellIndex n`. So the target should be:

```lean
theorem shell_card_eq_240_sigma3 (n : ℕ) (hn : 1 ≤ n) :
    (shell n).card = 240 * ArithmeticFunction.sigma 3 n :=
  calc (shell n).card = Nat.card (ShellIndex n) := (Nat.card_eq_finsetCard (shell n)).symm
    _ = Nat.card (V171.CoefficientShell n) := Nat.card_congr (V171.coefficientShellEquiv n).symm
    _ = 240 * ArithmeticFunction.sigma 3 n := card_latticeN_eq_240_sigma3 n hn
```

We did not compile this: your `ShellFrame` chain is at Lean 4.28 and we have not ported it.

## What you need to use it

The proof lives at Lean `v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, not at your pin. It uses
`ModularForm.levelOne_weight_four_rank_one`, which your Mathlib (`8f9d9cff`) does not have. That Mathlib also has the two
units your scope marks hardest and missing:

- U5: `Mathlib/NumberTheory/ModularForms/Discriminant.lean`: `ModularForm.discriminant` (`Δ = η²⁴`),
  `discriminant_S_invariant`, `discriminant_T_invariant`, `discriminant_ne_zero`, `exp_isBigO_discriminant`,
  `CuspForm.discriminant : CuspForm 𝒮ℒ 12`.
- U6: `Mathlib/NumberTheory/ModularForms/LevelOne/DimensionFormula.lean`: `levelOne_weight_four_rank_one`,
  `sturm_bound_levelOne`, `E₄_qExpansion_coeff_one`.

Two files carry everything else:

| file (in Tom's `rh-lean`) | lines | content |
|---|---|---|
| `intake/raw/plans_2026-11-02/e8_hodge/DLadder.lean` | 1,611 | `Qi`, the theta function, its `S` and `T` laws, `thetaE8MF`, `thetaE8MF_eq_E4`, `rE8_eq`; namespace `RH.Plans.DLadder` |
| `intake/raw/lattice_collab/pin/V319ShellCount.lean` | 115 | your two definitions, `R`, `R⁻¹`, `card_latticeN_eq_240_sigma3` |

`DLadder.lean` imports Mathlib only and compiles on its own at that revision (checked 2026-11-15: no errors).
`V319ShellCount.lean` as written imports our frozen copy of `rE8_eq` (`Definitions.Def_RH_DLadder`,
`Theorems.Thm_RH_DLadder_rE8_eq`, namespace `RH.DLadder`). To use it outside our repository, import `DLadder.lean` instead
and write `RH.Plans.DLadder.Qi`, `rE8`, `rE8_eq`; that variant is not compiled by us.

So the choice is yours: move the V319 unit to a newer Mathlib and take these two files, or stay at your pin and write
U2, U4–U7 as scoped. Your `U3/V319Theta.lean` compiles unchanged at our revision, so that unit at least needs no changes
to move.

## Also on our side, if useful

- Jacobi's four-square theorem, exact: `#{(a,b,c,d) ∈ ℤ⁴ : a²+b²+c²+d² = n} = 8·Σ_{d ∣ n, 4 ∤ d} d` for `n ≥ 1`
  (`RH.DLadder.Four.jacobi_four_squares`); your V173 has `m ≤ R₄(m)` for odd `m`.
- Hurwitz quaternions of norm `n` number `24·σ(odd part of n)` (`RH.DLadder.Four.card_S_eq`).
- `Z_{E8}(s) = 240 · 2^{-s} ζ(s) ζ(s − 3)` for `Re s > 4` (`RH.DLadder.ZE8_eq_zeta`).

## What this does not do

It closes the V319 count only. It says nothing about `OneSidedProjectedTwoWidthBound σ` / `SC1 σ`, `TwoWidthBound`, or
nodes S, I, M: we have no proof of any of those, and we have not read the Lean of V306–V318.
