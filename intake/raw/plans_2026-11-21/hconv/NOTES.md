# hconv (2026-11-21): what the deficit doors' convergence is, and what was wrong with it

`HconvCore.lean` (`RH.HconvCore`, `build.sh`): `DeficitLimit q`, `hconv_iff_ramanujanAt`, `hconv_iff_rh`, `hconv_iff_coin_pays`,
`hconv_two_of_lt_five`, `pointValue_not_hconv`, `intertwining_hconv_rh`. `HconvLevels.lean` (`RH.HconvLevels`,
`build_levels.sh`, against `TowerDoors` and `HconvCore` in `.lake/intake_build/`): `HconvLevels.out`, 9 theorems, no `sorry`,
`[propext, Classical.choice, Quot.sound]`.

## What was wrong (Tom: "hconv is different now", "change it something is wrong")

- `DeficitLimit q` asks for some forms, nonnegative, converging to `ζ`'s deficit. It names no level, and its `⇐`
  (`hconv_iff_ramanujanAt`) takes `ζ`'s deficit itself as the forms.
- The tower door (`RH.TowerDoors.riemannHypothesis_of_tower`) leaves its maps `Φ n y v` from windows to the pages free.
  `tower_hypotheses_of_ramanujanAt`: under `RamanujanAt q` any tower whose pages carry a mass-zero vector `uₙ` of positive
  pencil meets its hypotheses with `Φ n y v = √(d(v)/pencil(uₙ)) · uₙ`, `d(v)` `ζ`'s deficit. `tower_door_says_nothing`: for such
  a tower the door's input holds exactly when RH does, whatever the tower. `pointValue_not_hconv` (HconvCore) is the other side:
  the thesis's natural point-value maps cannot converge on the first rung.
- `photon_factor`, `photon_factor_cpow`: in a level `ζ` is the photon, `1 − (ℓ+1)u + ℓu² = (1 − u)(1 − ℓu)`, at `u = ℓ^{−s}` the
  Euler factors of `ζ(s)ζ(s − 1)`. The levels' cusp forms, where geometry gives Ramanujan (and today deep RH at every level,
  `RH.DeepEveryLevel`), are other `L`-functions.

## The change, in Lean

`Realisation T`: linear maps `Φ n y` from windows to page `n` that intertwine `T_q` with the page's Hecke matrix, send pole-free
windows to mass zero, and whose Gram forms `Σ mᵢ (Φ v)ᵢ²` converge to the Weil form. `familyPencil_realisation`: on it the
pencil is `4q·Gram(v) − Gram(T_q v)`. `deficitLimit_of_realisation`: the pencils converge to `ζ`'s deficit (the deficit doors'
`hconv`, now about the levels' own maps), nonnegative by the pages' Ramanujan; `riemannHypothesis_of_realisation`: RH.

`riemannHypothesis_of_gram`: but the Gram forms converging already give RH, with neither the intertwining nor the pages'
Ramanujan used: a sum of squares with positive masses is `≥ 0`. So in every form of this door the levels supply only
positivity, which any Gram form has; the geometry of the levels does no work in it. The changed `hconv` is a claim about the
levels (that `ζ`'s Weil form is a limit of the towers' Hecke-equivariant Gram forms); its converse from RH is not known and it
has not been tested in this form. The record's level-aspect numbers point the other way: the level sum of the levels' forms
tends to the trace formula's identity terms, `(p − 1)/12` (`plans_2026-11-21/exponent_lower/NOTES.md`, the limit form: limit
over `ζ`'s deficit 0.61, 0.015, 1.06, … on the battery windows), not to `ζ`'s deficit.

Where the geometry does work is per level, in the levels' own clock sums (`RH.GeometricClock.level_deepRH`); that the passage
to `ζ` cannot be a single Frobenius is `RH.GeometricClock.no_single_frobenius`.
