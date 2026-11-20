# latch_levels — the latch across levels: a Brandt trace is a coin count at the letter `p` (2026-11-20, quick test)

Tom: "for all levels we have it the same thing", "we have the coin flip", "memory and our convergence from last night, and the
icosian", "yes write the join onto the latch", "can you please focus on proving that". Quick test, not a receipt:
`scratch/trace_coins.py`, `scratch/trace_coins.out` (Sage, seconds).

## What was measured

Eichler's trace formula for the Brandt matrices of prime level `p` (Gross, *Heights and the special values of L-series*,
Prop. 1.9), against Sage's `BrandtModule(p).hecke_matrix(m).trace()` at `p = 11, 23, 37, 59, 101, 167`, `m = 1 … 12`:
**71 of 71 agree** (exact rationals).

  `Tr B_p(m) = Σ_{s² ≤ 4m} H_p(4m − s²)`, `H_p(0) = (p − 1)/24`,
  `H_p(N) = Σ_{orders O ⊇ O_{−N}, disc d} ½ (1 − {d/p}) h(d)/u(d)`.

`{d/p}` is the coin `χ_d` at the letter `p`: heads (`p` splits in `ℚ(√d)`) contributes nothing, tails (`p` inert) contributes
the class number `h(d)`. So the trace at level `p` counts, with class numbers as multiplicities, the coins for which the letter
`p` is tails (Deuring: the order of discriminant `d` embeds in the quaternion algebra at `p` exactly then).

Summed over the levels `p ≤ x` with the Riesz weight `log p (x/p − 1)` (the weight of `RH.GzDoor.Sz`), `p ∤ 2m`:

  `Σ_p log p (x/p − 1) · Tr B_p(m) = Σ_d c_m(d) · T_d(x)`,  `T_d(x) = Σ_{p ≤ x} log p (x/p − 1) (1 − {d/p})/2`,

checked at `m = 2, 3, 5, 6`, `x = 200, 800` to every printed digit (for example `m = 2`: `7563.1436` on both sides, coins
`d = −4, −7, −7, −8`; `m = 6`: `30731.8181`, coins `−8, −15, −20, −23, −24` with multiplicities `2, 4, 4, 6, 2`).

## The reading

* The latch at one level reads only the comb at the multiples of `log q` and, with any fixed weighting, tends to the smooth
  density (`latch_battery`, `icosian_latch`: the spread is frozen in the level; "the prime-sum part, which no level adds").
* The prime-sum part is in the level index. The tower's levels are the prime letters; summed over them the traces are the
  tails counts of the coins `χ_d`, `d = s² − 4m`, each with multiplicity its class number (of size `|d|^{1/2 ± ε}`: a
  multiplicity near the square root).
* With `Tr B_p(m) = σ₁(m) + (cusp trace)` for `p ∤ m` and the class number relation `Σ_d c_m(d) = 2σ₁(m) − λ(m)`,
  `λ(m) = Σ_{d | m} min(d, m/d)` (`m` not a square; checked on the coins the script prints for the four `m` above: `4 = 6 − 2`, `6 = 8 − 2`, `10 = 12 − 2`,
  `18 = 24 − 6`), the cusp side summed over the levels is

  `Σ_p log p (x/p − 1) · cuspTr_p(m) = −(λ(m)/2) · S¹(x) − ½ Σ_d c_m(d) · S¹_{χ_d}(x)` (up to the ramified letters),

  `S¹` the Riesz sum over the prime letters and `S¹_χ` its twist by the coin. The left side is on our side of the latch
  (cusp vectors, where the bound of Ramanujan holds at every level); the right side is the count the one-sided doors read
  (`GzDoor`, `GenDoor`, and the family door and letters dictionary of `plans_2026-11-20/family_door/`,
  `letters_characters/`).
* The outside tree's engine has the same three things: a CM order at a prime where it is inert, a count over the inert primes,
  a multiplicity near `√x` (`plans_2026-11-20/alpo_links/NOTES.md`).

## What it does not give

* The bound of Ramanujan on each form, `|a_f(m)| ≤ d(m)√m`, summed over the forms of a level, bounds `cuspTr_p(m)` by the
  dimension `≈ p/12` times `d(m)√m`. Over the levels `p ≤ x` that is of order `x²`, against a main term of order `x log x`:
  the bound form by form gives nothing here. The statement that would be new is cancellation of the cusp traces across the
  levels, to the square root: **for one non-square `m` and every `θ > ½`, `Σ_{p ≤ x} log p (x/p − 1) · cuspTr_p(m) ≥
  −(λ(m)/2) · S¹(x) − C x^θ`** (the tails direction; it is the bound `Σ_d c_m(d) S¹_{χ_d}(x) ≤ 2C x^θ` on the coins). That
  is of the strength of the Riemann hypothesis for the coins `χ_d`; it is the latch's open input said across the levels.
* Not in Lean: the trace formula itself (the record's `RH.BrandtTower` is abstract; its `T` is not tied to class numbers).
* Not read: whether new-physics' H-283 (Gross's trace formula with Serre's equidistribution) sums over the levels anywhere.

## The fluctuation against `√x` (`scratch/fluct.py`, `scratch/fluct.out`; quick test)

Tom: "measure the fluctuation against √x". `F_m(x) = Σ_{p ≤ x, p ∤ 2m} log p (x/p − 1) · cuspTr_p(m)`, levels to `10⁷`. The traces
at those levels are computed from the coins through the trace formula above (exact against Sage's Brandt modules at six
levels; control: the level sums at `x = 800` reproduce `trace_coins.out`, `7563.1436`, `9975.1326`, `16817.7505`,
`30731.8181`), not from Brandt modules at each level. `fluct = F_m + (λ(m)/2) S¹ − (linear term)`, the linear term from
`L′/L(1, χ_d)` (PARI) and the prime powers, with no fit.

| `m` | coins `d` (multiplicity) | `fluct/√x` over `10⁴ ≤ x ≤ 10⁷` (13 points): min, max, mean | `−(2σ₁(m) − λ(m))` |
|---|---|---|---|
| 2 | −4 (1), −7 (2), −8 (1) | −4.113, −3.701, −3.900 | −4 |
| 3 | −3 (1), −8 (2), −11 (2), −12 (1) | −6.291, −5.259, −5.876 | −6 |
| 5 | −4 (2), −11 (2), −16 (2), −19 (2), −20 (2) | −10.960, −8.559, −9.722 | −10 |
| 6 | −8 (2), −15 (4), −20 (4), −23 (6), −24 (2) | −19.170, −16.054, −17.676 | −18 |

So on this range the fluctuation is of size `√x` and no more: `fluct/√x` stays in a band of about ±10 % round a constant, and
the constant is `−(2σ₁(m) − λ(m))`, minus the sum of the coins' multiplicities. That constant is the squares: the sum runs over
the prime letters only (first windings), and a coin's second winding is always heads, which leaves `2√x` per coin
(`V_d(x) − a_d x = 2√x + √x Σ_γ x^{iγ}/(¼ + γ²)` when the coin's zeros are on the line; the band is the zeros' sum). This is
what the Riemann hypothesis for the coins `χ_d` predicts, seen to `10⁷`; it is a measurement of those coins' prime sums, not
a proof of the bound, and it says nothing beyond `10⁷`.

## The latch summed over the levels, on windows (`scratch/level_sum_windows.py`, `.out`; quick test, not a receipt)

Question: summed over the levels with the window's own weights, does the Brandt side carry the prime-sum part of ζ's deficit
that one level misses? Windows: `battery.py`'s eight, `x = 2 … 17`, `g = h/4 − h″`, all pole-free (`|M₀(g)|`, `|M₀(T₂g)|` at most
`2·10⁻¹³ ‖g‖₁`); `q = 2`; 853 s.

**Split.** `A_{T_q g}(t) = q(2A(t) + A(t + 2l) + A(t − 2l))`, `l = log q`, so `D_ζ = Arch − Prime`, `Arch = 4q(1/π)∫ĝ² sin²(τl) k`,
`Prime = Σ_n Λ(n) n^{−1/2} K_g(log n)`, `K_g(t) = 2q(2A(t) − A(t + 2l) − A(t − 2l))` (minus the second difference along `2l`).
Against `D = 8W(g) − W(T₂g)` with `T₂g` on its own nodes: relative difference `5·10⁻¹⁵ … 2·10⁻¹³` (spectral `A`), `≤ 2·10⁻¹²`
(`A` in space); `D` matches `battery.json`. The windows reach the letters `n < 4x`, so the levels are the primes `3 … 67` only.

**Across the levels.** With `w_p = (log p/√p) K_g(log p)`, `p ∤ 2m`: `Σ_p w_p Tr B_p(m) = Σ_d c_m(d)·½Σ_p w_p(1 − χ_d(p))` at every
window for `m = 2` (coins `−4, −7, −8`; `1, 2, 1`) and `m = 3` (`−3, −8, −11, −12`; `1, 2, 2, 1`), difference `≤ 1.1·10⁻¹³`,
Brandt and formula traces identical; hence exactly `P₁ = E_m + (2/N_m)·LT_m + (1/N_m)·TC_m = E_m − (2LC_m + TC_m)/λ(m)`
(`P₁` the prime letters, `E_m` the letters dividing `2m`, `LT`/`LC` the level sums of the traces / cusp traces, `TC` the coins'
twisted combs, `N_m = 2σ₁ − λ`): both forms equal `P₁` to every printed digit.

| `x` | `D_ζ` | `Arch` | `P₁` | `P₂` (powers) | `LC₂` | `TC₂` | `LC₃` | `TC₃` |
|---|---|---|---|---|---|---|---|---|
| 2 | 13503.3 | 11656.7 | 825.5 (+0.06) | −2672.1 (−0.20) | 0 | −1651.0 (−0.12) | 0 | −1290.3 (−0.10) |
| 2.5 | 5385.7 | 4118.0 | 205.6 (+0.04) | −1473.3 (−0.27) | 0 | −1106.9 (−0.21) | 0 | −890.4 (−0.17) |
| 3 | 2540.2 | 2043.8 | −39.0 (−0.02) | −457.4 (−0.18) | 406.8 (+0.16) | −975.8 (−0.38) | 203.4 (+0.08) | −402.4 (−0.16) |
| 4 | 1181.3 | 841.0 | −47.2 (−0.04) | −293.1 (−0.25) | −306.0 (−0.26) | 660.0 (+0.56) | −153.0 (−0.13) | 132.2 (+0.11) |
| 5 | 386.6 | 246.3 | −45.0 (−0.12) | −95.3 (−0.25) | 33.0 (+0.09) | 0.5 (+0.00) | −56.6 (−0.15) | −29.5 (−0.08) |
| 7 | 216.9 | 144.6 | 82.0 (+0.38) | −154.3 (−0.71) | −4.2 (−0.02) | −170.3 (−0.79) | −63.0 (−0.29) | −79.5 (−0.37) |
| 11 | 81.8 | 19.0 | −61.0 (−0.75) | −1.8 (−0.02) | −53.3 (−0.65) | 153.7 (+1.88) | 24.2 (+0.30) | −5.1 (−0.06) |
| 17 | 27.2 | −7.4 | 33.3 (+1.22) | −67.9 (−2.49) | −100.7 (−3.70) | 153.1 (+5.62) | −55.3 (−2.03) | −1.8 (−0.07) |

(brackets: the term over `D_ζ`; `P₁`, `P₂` are the values inside `Prime`, so they enter `D` with a minus sign; `LC = 0` at
`x ≤ 2.5`: the levels `3, 5, 7` have no cusp form.) Signs over the windows: `Arch` `+++++++−` (negative at `x = 17`), `P₁`
`++−−−+−+`, `P₂` all `−`, `LC₂` `−0+−+−−−`, `TC₂` `−−−++−++`, `LC₃` `00+−−−+−`, `TC₃` `−−−+−−−−`. No term has a fixed sign but
`P₂`; at the widest windows the cusp level sums and the twisted combs are each several times `D_ζ` and cancel.

**The latch.** `W1` at `p = 2003` recomputed with `battery.py`'s own `task` (matches `battery.json` to `2·10⁻¹³`).

| | 7 windows `x ≤ 11` | 8 windows `x ≤ 17` |
|---|---|---|
| before, `W1/D` | **1.385** (reproduces 1.39) | 2.079 |
| `W1` against `Arch` alone (`s` by least squares, `s = 0.0215`) | 4.61 (`sW1/Arch` 1.00 … 4.60) | — (`Arch < 0` at 17, `W1 > 0`) |
| after: `(sW1 − P₁ − P₂)/D`, `s` fitted to `Arch` | 1.84 | 2.88 |
| after: the same, `s` minimising the spread | 1.385 at `s → ∞` (the before value) | 2.079 at `s → ∞` |
| after with the prime letters only, `(sW1 − P₁)/D`, best `s` | 1.385 at `s → ∞` | 1.670 (`s = 0.079`) |

Controls: (a) random ±1 in place of `χ_d(p)`: the identity fails at every window (for example `m = 2`, `x = 2`: 1459.0 against
2476.5); (b) Eichler's formula against `BrandtModule(p).hecke_matrix(m).trace()`, `p = 3 … 67`, `m = 2 … 12` non-square, `p ∤ m`:
155 of 155; (c) the split as above, and `(Arch − P₁ − P₂)/D = 1` to `2·10⁻¹²`.

Reading. The across-levels identity is exact, and it is a rewriting: the level-summed traces plus the coins' twisted combs are the
prime letters' sum itself, so adding "the level-summed prime part" to the Brandt side is adding `Prime` by hand, and the
remaining question is only whether one level's `W1` matches `Arch`. It does not: `sW1/Arch` drifts from 1.00 to 4.60 over
`x = 2 … 11` and `Arch` changes sign at `x = 17` while `W1` cannot, so with the exact prime part added the spread gets worse
(1.385 → 1.84, 2.08 → 2.88), and no scale improves on leaving it out, except the 1.67 at 8 windows from subtracting the prime
letters without the powers, which is not the deficit and fits one scale to the one outlying window. On these windows the levels
reached are only `3 … 67`; the level sum adds no information the prime sum did not already hold, and the single level's miss is
in its smooth part as much as in the prime part.
