import Framework.Bedrock.Constants
import LeanSage
import Mathlib.Data.List.Basic
import Mathlib.Tactic.NormNum

/-!
# `KerrExtremalityGolden` — why the cell is 8-dimensional: golden extremality only at `d = 8`

## The claim

The extremal equal-spin Myers–Perry black hole in `d` spacetime dimensions has horizon /
spin ratio (Chapter 4 §4.1.2)

  `r₊ / a = 1 / √(d − 3)`,

so `(r₊/a)² = 1/(d − 3)` and the **extremality discriminant** is the integer `D(d) = d − 3`.
The ratio is *golden* — `r₊/a = 1/√5 = 1/(φ + 1/φ)` — exactly when `D(d) = 5`, i.e. `d = 8`.
This is the framework's first forcing: the cell dimension is locked to `8` because that is
the unique dimension where Kerr extremality coincides with the golden (icosahedral / `H₄`)
fold of the jitterbug ladder (`fresh_start/21` §3.7, `fresh_start/18` §1.5; Chapter 4 §4.1.2,
§4.5.1).

The comparison across the cascade dimensions `{8, 16, 24}` (the stacking tower of
`DimensionalTower.lean`) plus the comparison rung `d = 5` and the echo rung `d = 32`:

| `d` | `D = d − 3` | `r₊/a` | note |
|---|---|---|---|
| 5 | 2 | `1/√2` | the Koide / Hashimoto / 8-fold-crystallographic `√2` (spin-½), *not* golden |
| **8** | **5** | **`1/√5`** | **golden — the physical cell (3 spins = 3 colours)** |
| 16 | 13 | `1/√13` | heterotic rung, not golden |
| 24 | 21 | `1/√21` | 3-generation / Leech rung, not golden |
| 32 | 29 | `1/√29` | the `15 = n_c·S` spin-count echo, not golden |

So among the cascade, `d = 8` *uniquely* gives the golden discriminant `5`. The spin-axis
count `⌊(d−1)/2⌋ = (d−2)/2` for `d = 8k` is the `4k − 1` tower `{3, 7, 11, 15} =
{n_c, b, β₀, n_c·S}` (`DimensionalTower.lean`), with the `d = 32` rung's `15 = 3·5` the
`n_c · S` echo of the `15` supersingular curves — a true echo, not the cell, because only
`d = 8` is golden.

## Tier discipline

* The discriminants `D(d) = d − 3`, the uniqueness of `D = 5` at `d = 8`, and the spin-axis
  tower are **theorem-grade** (decidable `Nat`).
* `√5 = φ + 1/φ` (golden), `√2` (Koide), and "the cell is 8D because extremality is golden
  there": the golden/`√2` identities are classical; "the cell IS this object" is
  **identification-grade** (Chapter 4 §4.1, §4.1.8).

## Source pointers

* `fresh_start/21` §3.7 ("Why the cell is 8-dimensional — the Kerr lock"): `r₊/a = 1/√(d−3)`
  golden only at `d = 8` (`d = 5 → 1/√2`, `d = 16 → 1/√13`, `d = 24 → 1/√21`).
* `fresh_start/18` §1.5 (the spin-axis ladder `n = (d−2)/2`, `r₊/a = 1/√(d−3)`).

## Cross-references

* `Framework/Cascade/DimensionalTower.lean` — the `4k − 1` spin tower `{3, 7, 11}` and
  `4k` vertex tower `{4, 8, 12}`.
* `Framework/Cascade/E8H4GoldenFold.lean` — the 8D jitterbug `E₈ → H₄ ⊕ φH₄` (the golden
  fold that `d = 8` locks onto).
* `Framework/Substrate/SpinAxisTimeGeometry.lean` — the magic angle of the three `d = 8` spins.
-/

namespace Framework.Substrate

/-- The extremality discriminant `D(d) = d − 3`; `(r₊/a)² = 1/D(d)`. -/
def extremalityDiscriminant (d : Nat) : Nat := d - 3

/-- **The discriminants across the cascade** `d ∈ {5, 8, 16, 24, 32}` are `{2, 5, 13, 21, 29}`. -/
theorem cascade_discriminants :
    [5, 8, 16, 24, 32].map extremalityDiscriminant = [2, 5, 13, 21, 29] := by decide

/-- **Golden discriminant `D = 5` only at `d = 8`** among the cascade dimensions. The cell's
    extremality `r₊/a = 1/√5` is golden uniquely at `d = 8`. -/
theorem golden_only_at_d8 :
    extremalityDiscriminant 8 = 5 ∧ extremalityDiscriminant 5 ≠ 5 ∧
    extremalityDiscriminant 16 ≠ 5 ∧ extremalityDiscriminant 24 ≠ 5 ∧
    extremalityDiscriminant 32 ≠ 5 := by decide

/-- **The `d = 5` rung gives `D = 2` (the `√2` discriminant)** — the Koide / Hashimoto /
    8-fold-crystallographic `√2` (spin-½), the framework's *other* irrational, distinct from
    the golden `√5` of the 8D cell. -/
theorem d5_gives_sqrt2 : extremalityDiscriminant 5 = 2 := by decide

/-- **The spin-axis tower `(d−2)/2` for `d = 8k`** is `{3, 7, 11, 15} = {n_c, b, β₀, n_c·S}`
    at `k = 1, 2, 3, 4`. -/
theorem spin_axis_tower :
    [8, 16, 24, 32].map (fun d => (d - 2) / 2) = [3, 7, 11, 15] := by decide

/-- **The `d = 32` echo `15 = 3·5 = n_c · S`** is the `15` supersingular curves echoed at the
    fourth rung; an echo only, since `d = 32` (`D = 29`) is *not* golden — the physical cell
    is `d = 8`. -/
theorem cell_count_echo : (15 : Nat) = 3 * 5 := by decide

end Framework.Substrate
