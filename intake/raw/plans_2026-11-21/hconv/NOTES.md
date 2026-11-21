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

## The fill test on finite spans (Tom: "see if you can run the lean kernal and figure out what the linear algrebra is that fills it", "Yes, run it")

What fills `reach` on a finite span. A realisation that intertwines `T_q` with the pages' Hecke matrices makes the `T_q`-moments
of the limit form those of the pages' Hecke matrices on mass-zero vectors, whose spectrum is in `[−2√q, 2√q]`. So on a span of
windows `g_a` the moment matrices `C_k[a,b] = W(g_a, T_q^k g_b)` must be those of a positive measure on that interval:
`H_K = [C_{i+j}] ⪰ 0` and `L_K = [4q C_{i+j} − C_{i+j+2}] ⪰ 0` (for a measure on an interval these, at every order, are also
enough). The linear algebra that fills it is that moment (spectral) factorisation of `ζ`'s Weil form under `T_q`.

**Lean (exact, every page, every order)**, in `HconvIwasawa.lean` (12 theorems printed, standard axioms):
`heckeApply_massZero` (the Hecke matrix keeps mass zero, from Eichler's balance and Ward's count), `heckePow_massZero`,
`localized_moment_nonneg` (on a Ramanujan page every `w = Σ_{k≤K} cₖ Bᵏ u`, `u` mass-zero, has `4q‖w‖² − ‖Bw‖² ≥ 0`).

**Quick test, `ζ`'s side** (`scratch/iwasawa_fill.py`, `sage -python`, 242 s, output `scratch/iwasawa_fill.out`; not a receipt).
The record's localized pole-free windows (`plans_2026-11-20/level_join/scratch/phi4_lower.loc_space`, imported unchanged),
`T_q g = √q (g(· + log q) + g(· − log q))`, so `T_q` multiplies `ĝ` by `2√q cos(τ log q)`. Prime side: the Weil kernel
`archK − 2 Σ_{n ≤ y q^k} Λ(n) n^{−½} cos(τ log n)` on the τ-grid to 3000. Zero side: the 2469 zeros to height 3000. Fake: the
zero side with the zero nearest `γ₀` (30.425 at level 5, 59.347 at level 11) replaced by an off-line quartet `γ₀ ± 0.25 i`.
The prime and zero sides agree to `1.2e−14` at every setting, with normalisation exactly `2` (the zeros' two signs), so the
prime-side numbers are `ζ`'s. Smallest eigenvalue over largest:

| q | y | N | W = C₀ | H₁ | H₂ | L₀ | L₁ | fake: W, H₁, H₂, L₀, L₁ |
|---|---|---|---|---|---|---|---|---|
| 2 | 5 | 4 | 1.30e−2 | 3.51e−4 | 1.46e−5 | 1.76e−2 | 5.63e−4 | +1.0e−2, +3.1e−4, **−6.1e−4**, +1.3e−2, +3.9e−4 |
| 2 | 5 | 8 | 8.74e−3 | 5.82e−4 | 2.06e−5 | 4.23e−3 | 5.54e−4 | +5.6e−3, **−6.0e−3**, **−9.7e−3**, +2.9e−3, **−5.7e−3** |
| 2 | 11 | 4 | 4.98e−3 | 1.05e−4 | 9.87e−6 | 4.43e−3 | 1.79e−4 | all as `ζ` |
| 2 | 11 | 8 | 1.41e−3 | 1.25e−4 | 4.99e−6 | 1.35e−3 | 1.00e−4 | all as `ζ` |
| 3 | 5 | 4 | 1.30e−2 | 2.35e−4 | 3.88e−6 | 5.44e−3 | 8.25e−4 | +1.0e−2, +2.4e−4, **−5.3e−3**, +4.1e−3, +5.0e−4 |
| 3 | 11 | 4 | 4.98e−3 | 6.20e−5 | 8.24e−6 | 5.12e−3 | 5.56e−5 | all as `ζ` |

Reading. On every span tested `ζ`'s `T_q`-moments meet the tower's fill conditions (all positive, smallest `3.9e−6` relative),
so on these spans a Hecke-equivariant realisation is not ruled out: the moment factorisation exists. The test has power: one
zero moved `0.25` off the line at height 30 is caught at level 5 by the Hecke moments `H₁, H₂, L₁` while `W` itself stays
positive on the same span, so the Hecke structure sees what the Weil form alone misses there. At level 11 the fake at height
59 is not caught (these windows do not resolve that height). The kernel certifies the tower side exactly (above); `ζ`'s side
is quadrature, checked against the zeros to `1e−14` but not certified, and a kernel certificate of it needs certified entries
(about ten digits near the edge, `compute/receipts/2026-10-30_band_sweep/`). Not tested: whether the icosian pages' spectra
fill `[−2√q, 2√q]` up the tower (no tower data in the record).

## Do the tower's pages fill the interval (Tom: "well test it now to see if it fill")

Quick test `scratch/tower_fill.py` (`sage -python`, output `scratch/tower_fill.out`, spectra `scratch/tower_fill_spec_n.npy`; not a
receipt). The pages: icosian Eichler orders `I ∩ πⁿ I π⁻ⁿ` of level `3ⁿ` (3 inert in `ℤ[φ]`, norm 9; `π` of reduced norm 3 and
reduced trace 2, a unit mod 3, so `πⁿ` is primitive), classes by `(2)`-neighbours, with `compute/sage/icosian_167/ic_core.py` and
the class builder of `plans_2026-11-21/amplified_weights/scratch/icosian_amplified.py` (`πⁿ` in place of `π`; functions
imported unchanged). The mass `Σ 1/eᵢ = (9ⁿ + 9ⁿ⁻¹)/60` checks at every page. Hecke primes `(2)` (`N = 4`) and `11a` (`N = 11`,
generator `3 + φ`); eigenvalues of `E^{−½} B E^{½}`, the photon `N + 1` removed, `x = λ/(2√N)`.

| page | level | classes | `(2)`: max `|x|` | largest gap | distance to Kesten–McKay | `11a`: max `|x|` | largest gap | distance |
|---|---|---|---|---|---|---|---|---|
| 1 | 3 | 1 | – | 2.000 | – | – | 2.000 | – |
| 2 | 9 | 2 | 0.250 | 1.250 | 0.628 | 0.000 | 1.000 | 0.500 |
| 3 | 27 | 14 | 1.000 | 0.750 | 0.243 | 0.905 | 0.452 | 0.269 |
| 4 | 81 | 122 | 1.000 | 0.198 | 0.091 | 0.949 | 0.083 | 0.070 |
| 5 | 243 | 1094 | 1.000 | 0.043 | 0.034 | 0.990 | 0.019 | 0.036 |

(Largest gap: the longest stretch of `[−1, 1]` with no cusp eigenvalue, endpoints included. Distance: Kolmogorov, to the
Kesten–McKay law of the `(N + 1)`-regular tree.) No eigenvalue leaves the bound: at `(2)` some sit exactly on it, `λ = ±4`
(1, 2, 5 of them at pages 3, 4, 5; `max |x| − 1 ≤ 1.2e−14`), allowed because `N = 4` is a square; at `11a` the largest is
`0.990`. At page 5 the largest gaps are inside the interval (`[0.114, 0.156]` at `(2)`, `[0.954, 0.973]` at `11a`).

Reading. Yes: up the tower the pages' cusp spectra fill `[−2√q, 2√q]`. The largest gap falls by 3.8 to 5.4 per layer and the
spectra approach Kesten–McKay, at both Hecke primes. So the tower has the spectral room the fill test asked for: any measure
on the interval, `ζ`'s moment measures on the tested spans among them, is approximated by vectors on a high enough page. With
the fill test, both necessary conditions hold where they were tested: `ζ`'s side (its `T_q`-moments are those of measures on
the interval) and the tower's (its spectra fill the interval). What is left of `reach` is one linear family, compatible with the
degeneracy maps and intertwining `T_q`, realising those measures for all windows at once. The filling is the level-aspect law,
the same for every such tower, and carries nothing of `ζ`: the identification has to come from the maps.
