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
