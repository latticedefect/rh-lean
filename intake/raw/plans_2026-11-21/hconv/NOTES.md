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

## On the Iwasawa tower (Tom: "we should use isosawra towers now")

`HconvIwasawa.lean` (`RH.IwasawaHconv`, `build_iwasawa.sh`, against `TowerDoors` and `HconvCore`): `HconvIwasawa.out`, 7
theorems, no `sorry`, standard axioms. On `RH.TowerDoors.IcosianIwasawa` (pages the icosian levels `𝔭ⁿ⁺¹`, the degeneracy maps
`down n`, `mass_down`: the masses over a class add up to `N𝔭` times its mass), as a structure: no instance of it is built in
Lean here.

- `gram_avg_le`: the fiber average down one layer does not raise the Gram form, `Gram_n(avg u) ≤ Gram_{n+1}(u) / N𝔭`
  (Sedrakyan, Mathlib's `Finset.sq_sum_div_le_sum_sq_div`, on each fiber).
- `ngram_mono`: along a family compatible with the tower (`IsMartingale`: each page the fiber average of the next) the Gram
  forms normalised by `N𝔭ⁿ` increase; `ngram_converges`: bounded, they converge to their supremum.
- `avg_pullback`, `ngram_pullback`: a vector pulled back from a lower page (an old form) is a martingale whose normalised Gram
  stays the same: what a martingale gains up the tower is what each new layer adds.
- `IwasawaRealisation`: linear maps from windows to the pages, compatible with the tower, intertwining `T_q`, mass-zero on
  pole-free windows, whose normalised Gram forms stay below the Weil form and reach it in the supremum. `tendsto_weilForm`:
  the convergence then holds by the tower alone; `riemannHypothesis_of_iwasawa`: RH.

Reading. On a general tower `hconv` is a convergence, and it says nothing about the tower (`tower_door_says_nothing`). On the
Iwasawa tower the convergence is free for every compatible family, so the input is an identification: the supremum of the
normalised Gram forms up the tower is the Weil form. It is still at least RH (the door), its converse from RH is not known,
and the linearity matters: without it a single old form, scaled, would meet the conditions under RH (`ngram_pullback`). The
intertwining and the pages' Ramanujan are carried but not used by the door, as in `riemannHypothesis_of_gram`.

Which part is open (`HconvIwasawa.lean`, 9 theorems printed): `riemannHypothesis_of_below`: the inequality half (normalised
Gram forms below the Weil form) already gives RH; `zero_meets_all_but_reach`: under RH the zero map is linear, a martingale,
intertwines `T_q`, is mass-zero and stays below. So what the Iwasawa `hconv` asks beyond RH is exactly `reach`: that the
tower's normalised Gram forms rise all the way to the Weil form.
