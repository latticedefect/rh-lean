# additive_overdraft — results (run and written up 2026-11-17)

VERDICT: INCONCLUSIVE by the registered rule, because control C2 failed (its tolerance was below the basis's own convergence
at level 4; the values equal `widen_budget`'s at the same `J` to every printed digit, `RUN.md`). Without that control the rule
gives NEG: H3 holds (no refund when each prime enters as its whole Euler factor) and H2 fails (no `1.8·e^L` law). H1 holds (the
one-prime claim, at `x = 5/2` only), H2′ fails in the odd sector at small `x`, H4 and H5 hold; the amendment's H6 is not
resolved in `J`, H7 holds where resolved.

Every number is in `data/` (`tables.md` is the report). `J = 60`, 60 digits unless said; in brackets `|J60 − J40|`.

## Controls
* **C1 PASS:** even-sector `G`, `Ar`, `Pr_m`, `c` equal `widen_budget.level`'s at levels 3, 5, 10 (`J = 20`, 60 digits): difference `0`.
* **C2 FAIL (tolerance mine):** photon-free minima `9.4532792944·10⁻⁴`, `9.8777454962·10⁻⁸` at levels 3, 4 against the record's
  `J = 80` values `9.4510342523·10⁻⁴`, `9.8548933419·10⁻⁸`: relative `2.4·10⁻⁴`, `2.3·10⁻³` (registered `≤ 10⁻³`). Post hoc:
  equal to `widen_budget.jsonl`'s `J = 60` rows in all printed digits.
* **C3 PASS:** the odd full form's bottom `0.073104` (level 2) and `1.4934·10⁻⁵` (level 3) are above the sealed bounds `0.048854`
  (`oddSector_two_ge`) and `5·10⁻⁶` (`oddSector_three_ge`).
* **C4 PASS:** every square `D_n + Pr_n` has bottom `≥ −4.5·10⁻⁶⁰` (levels 10, 36, both sectors).
* **C5 PASS:** 40 against 60 digits at `J = 40`: the O(1) quantities identical (difference `0` in double precision).

## H1 (the one-prime claim): holds at `x = 5/2`, and only up to `x = 2.599`
At `x = 5/2` (only `n = 2` below `x`) the residual is positive off the pole direction in both sectors: `R⊥ = +0.0424` [1e-6]
(even), `+0.3910` [2e-4] (odd); `R` has exactly one negative direction in each sector (`−0.0515`, `−0.5930`), so the deficit
has rank 2, and the pole entries are `+0.0819` (even, `cosh`) and `−0.4564` (odd, `sinh`): the thesis's block `(+0.040, −0.356)`
in its bump class, with the negative entry the odd sector's, where `weilS`'s pole term is `−2s²`. But it is not a one-prime
fact: with the same single prime the off-pole residual changes sign at `x* = 2.5990` (even) and `2.9553` (odd) (`data/thresh.jsonl`);
at `x = 3`, `R⊥ = −0.1986` (even), `−0.0269` (odd).

## H2, H2′ (the overdraft): no `1.8·e^L` law; the overdraft is the edge occupancy
`−R⊥/√x` rises with the level instead of sitting near 1.8: `0.47, 0.62, 0.79, 0.92, 1.02, 1.18, 1.40, 1.55` (even) and `0.26,
0.47, 0.63, 0.80, 0.90, 1.08, 1.35, 1.54` (odd) at `x = 4, 5, 6, 8, 10, 16, 36, 100` (H2 fails at every level). Against
`ψ½(x) = Σ_{n<x} Λ(n) n^{−1/2}`, the occupancy at the window edge, the even sector sits at `0.81 … 1.01` from `x = 4` on, the odd
sector at `0.46 … 0.91`, reaching `0.87 … 0.91` from `x = 16` (H2′ fails in the odd sector below `x = 7`). The bottom vector of
`R` lives at the window edge (fraction of `∫ g²` in `|y| > a/2`: `0.47` at 4, `0.66` at 10, `0.98` at 100, even) and carries
occupancy `0.79 … 16.0` against `ψ½ = 1.12 … 16.9`; in the even sector it is photon-free (pole fraction `0.00–0.01`), in the
odd sector it is the `sinh` representer (`0.93–0.99`). It is not one direction: `R` is negative on `3, 5, 8, 15, 29, 57, 59` of
the 60 directions at `x = 4, 5, 6, 8, 10, 16, 100` (even). At the edge every prime power's partner point has left the window,
so its square charges `Λ(n)n^{−1/2}` with no cross term against it; `ψ½(x) = 2√x − ζ′/ζ(½) + …` by the explicit formula, so the
coefficient of `e^L` creeps toward 2.

## H3 (the inference: the prime part enters multiplicatively): no refund per prime
* Natural tail (the sections kernel as it is): on level-`x` windows nothing changes (the powers `p^m ≥ x` are not seen and their
  windowed squares are empty); on the line one prime's whole factor bottoms at `−2 log p/(√p − 1)` (sealed `poissonK_le`,
  `Ex_zero`), every power's diagonal at once: `Σ = 3.35, 6.35, 11.3, 40.5` at `x = 5/2, 3, 10, 100`, against `ψ½ = 0.49, 0.49,
  3.54, 16.9`.
* Free far tail per prime (the least constant diagonal any completion of one prime's factor needs on the window, the top of the
  windowed prime operator): `δ_p = log p/√p` exactly while one power is seen (`0.490, 0.634, 0.720, …`, the
  Carathéodory–Fejér bound), and `Σ_p δ_p = 1.124, 1.522, 2.242, 3.767, 5.20, 9.77, 18.03` at `x = 4, 5, 6, 10, 16, 36, 100`:
  at least `ψ½(x)`, above it from `x = 9/2`. No refund (H3a holds).
* One diagonal for all primes jointly: `δ_P = 0.901, 1.219, 1.539, 2.506, 3.635, 6.243, 11.084` (even), `δ_P/ψ½ = 0.80, 0.83,
  0.70, 0.71, 0.73, 0.69, 0.66`: a partial refund. Every constant-diagonal residual is negative off the pole from `x = 3` on
  (`R_J⊥ = −0.41 … −12.67` even, `−0.11 … −3.24` odd; `R_E⊥` lower) (H3b holds).

## H4 (the pole block)
The odd entry (`sinh`) is negative at every level, `−0.456` (5/2) … `−4.40` (10) … `−20.37` (100) for `R`, `−0.52 … −9.26` for
`R_J`. The even entry (`cosh`) stays near 0: `+0.022 … +0.128` for `R` up to `x = 16`, `−0.065`, `−0.349` at 36, 100; for `R_J`,
`−0.17 … +0.003`. In the even sector the top eigenvector of the joint prime operator is the `cosh` representer (overlap²
`0.86, 0.92, 0.96, 0.98, 0.99, 0.995` at `x = 6, 8, 10, 16, 36, 100`, `data/offpole.jsonl`): the primes' coherent mode is the
photon direction, and the pole pays it there (the window's form of the sealed `chebyshev_slice`).

## H5 (the photon weight of a completion is pinned to 2): holds, resolved at every level
A completion of the sections kernel `Ex + Σ d_j cos(τ s_j) + κ·photonK(log x) ≥ 0` (`s_j > log x`) forces
`A₀ + κ(c² − s²) ≥ 0` on every level-`x` window, so `κ_min ≤ κ ≤ κ_max`:

| `x` | `2 − κ_min` (even) | `κ_max − 2` (odd) | full even bottom | full odd bottom |
|---|---|---|---|---|
| 2 | 2.40·10⁻³ | 12.2 | 1.33·10⁻³ | 7.31·10⁻² |
| 5/2 | 1.66·10⁻⁵ | 0.180 | 1.03·10⁻⁵ | 1.69·10⁻³ |
| 3 | 8.49·10⁻⁸ | 1.34·10⁻³ | 5.54·10⁻⁸ | 1.49·10⁻⁵ |
| 4 | 1.10·10⁻¹² | 3.58·10⁻⁸ | 7.57·10⁻¹³ | 4.77·10⁻¹⁰ |
| 5 | 1.31·10⁻¹⁷ | 6.68·10⁻¹³ | 9.31·10⁻¹⁸ | 9.70·10⁻¹⁵ |
| 6 | 1.02·10⁻²² | 8.90·10⁻¹⁸ | 7.38·10⁻²³ | 1.36·10⁻¹⁹ |
| 7 | 9.31·10⁻²⁸ | 9.97·10⁻²³ | 6.82·10⁻²⁸ | 1.58·10⁻²⁴ |

(80 digits; `J = 40` agrees to 7% or better.) `2 − κ_min ≈ 1.4–1.8 ×` the full even bottom and `κ_max − 2 ≈ 63–167 ×` the full
odd bottom. The natural weight 2 (the Ward counterterm's, `2026-11-16_ward_completion`) is inside, and nothing else is, to the
level's margin.

## The amendment (H6, H7): the joint prime operator off the photon
`top(T⊥)` on the pole complement is not resolved in `J` from `x = 9/2` on: it rises with the basis (`1.86 → 2.13` at `x = 100`,
`1.92 → 2.37` at 36, `2.08 → 2.39` at 16, from `J = 40` to 60, both sectors), so the scratch's reading "flat near 1.9 while
`ψ½` grows" was at least in part the basis size. H6 is undecided. The classes are nested, so `J = 60` gives lower bounds
(`top(T⊥) ≥ 2.13` at `x = 100`); the operator inequality `T ≤ D` gives `top(T⊥) ≤ ψ½(x)`. H7 holds at the only resolved level
`x = 4` (`bottom(Ar⊥) − top(T⊥) = −1.055` even, `−0.753` odd) and its value falls with `J` elsewhere.

## What it says
* The thesis's identity holds (by construction, squares positive to `10⁻⁶⁰`), its one-prime positivity holds at its window
  `x = 5/2` and fails by `x = 2.6`, its overdraft exists but is the window-edge occupancy `≈ ψ½(x)` of the per-power squares,
  not a `1.8·e^L` law, and its inference does not hold in the form "each prime as its Euler factor": a whole local factor pays
  at least what its powers' squares pay. A refund appears only when all primes share one diagonal, and most of it is the
  coherent mode the pole already pays.
* A completion of the sections kernel cannot move the photon weight off 2 by more than the level's margin, in either direction.

## What it does not say
Nothing here is a positivity proof or bears on `widen_core_ge_three` directly. The basis is Legendre to `J = 60`, both
parities; the class-restricted bottoms are upper bounds for the true ones. The `κ` interval's sufficiency (that any `κ` in it
admits a completion) is Krein's extension theorem, cited and not checked, and gives a measure, not the door's finite cosine sum.
