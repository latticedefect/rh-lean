# photon_inheritance — results (run and written up 2026-11-15)

VERDICT: NEG by the registered rule (H1 fails at resolved levels: `λ_PF(x+1) < λ_full(x)` at `x = 2.0 … 2.3`, ratios 0.713, 0.771, 0.835, 0.913; it holds from `x = 2.4` to `4.0` with the ratio rising from 1.02 to 4.47). Every control passes. H2 fails by its rule at the same four levels (a photon is worth 0.960 to 0.990 levels there, 1.00 to 1.14 above). H3 is not supported (overlaps 0.616 to 0.643).

Every number is in `data/results.json`.

## Controls
* **C1 PASS:** at `N = 64`: `λ_PF(3) = 9.492·10⁻⁴`, `λ_PF(4) = 1.020·10⁻⁷`, `λ_PF(5) = 3.595·10⁻¹²` (`widen_budget`: `9.451·10⁻⁴`,
  `9.855·10⁻⁸`, `3.126·10⁻¹²`); margin `−(1 + 2R(3)) = 4.301·10⁻⁸` (`widen_budget`: `4.24·10⁻⁸`); `μ₀(3) = −2.170`
  (`photon_index`: `−2.165` at `x = 2.99`).
* **C2 PASS:** `τ` to 4000 at `x = 3, 4, 5`: the resolved values change by `3·10⁻⁵` to `6·10⁻⁴` relatively.
* **C3 PASS:** `λ_full ≤ λ_PF ≤` second eigenvalue of the full form at every level and size (`1.2·10⁻¹⁵`).
* **C4 PASS:** no increase along the grid among resolved values.
* Resolved: `λ_full` at the 21 levels `2.0 … 4.0`; `λ_PF` at the 32 levels `2.0 … 5.1`. Below `5·10⁻¹³` the full form's least
  value is at the floor of double precision (`±10⁻¹⁵` from `x = 4.6`).

## The levels (`N = 64`)
| x | `λ_full` | `λ_PF` | `μ₀` (pole-free) | margin `−(1+2R)` | `M₀²/‖g‖²` of the full minimiser |
|---|---|---|---|---|---|
| 2.0 | 1.331·10⁻³ | 0.5472 | −1.286 | 1.202·10⁻³ | 0.554 |
| 2.5 | 1.031·10⁻⁵ | 5.243·10⁻² | −1.813 | 8.334·10⁻⁶ | 0.619 |
| 3.0 | 5.610·10⁻⁸ | 9.492·10⁻⁴ | −2.170 | 4.301·10⁻⁸ | 0.652 |
| 3.5 | 2.531·10⁻¹⁰ | 1.201·10⁻⁵ | −2.544 | 1.879·10⁻¹⁰ | 0.674 |
| 4.0 | 8.045·10⁻¹³ | 1.020·10⁻⁷ | −2.835 | 5.840·10⁻¹³ | 0.689 |
| 4.5 | (floor) | 6.640·10⁻¹⁰ | −3.110 | (floor) | 0.701 |
| 5.0 | (floor) | 3.595·10⁻¹² | −3.334 | (floor) | 0.710 |

The pole-free form has one negative direction at every level (`μ₀` from `−1.29` to `−3.59`, its second eigenvalue equal to
`λ_PF` to four digits), as `photon_index` and `widen_budget` found. The full form's least value is `1.3` times the margin
`−(1 + 2R)` at every resolved level (1.11 at `x = 2`, 1.38 at `x = 4`). Its minimiser carries a large pole moment
(`M₀²/‖g‖²` between 0.55 and 0.71): the full form's near-zero direction is mostly photon.

## H1: `λ_PF(x+1) ≥ λ_full(x)` — fails at the four lowest levels
| x | 2.0 | 2.1 | 2.2 | 2.3 | 2.4 | 2.5 | 2.6 | 2.8 | 3.0 | 3.2 | 3.4 | 3.6 | 3.8 | 4.0 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `λ_PF(x+1)/λ_full(x)` | 0.713 | 0.771 | 0.835 | 0.913 | 1.018 | 1.164 | 1.365 | 1.674 | 1.818 | 1.952 | 2.319 | 2.952 | 3.461 | 4.469 |
| `λ_PF(x+1)/margin(x)` | 0.790 | 0.879 | 0.977 | 1.092 | 1.241 | 1.441 | 1.711 | 2.139 | 2.371 | 2.584 | 3.107 | 3.999 | 4.735 | 6.157 |

The ratio increases with the level without exception on the 21 resolved levels. With the constant 1 at a shift of exactly
one level the bound is false at the bottom; `λ_PF(x+1) ≥ 0.7·λ_full(x)` holds at every resolved level, and so does
`λ_PF(x+1) ≥ λ_full(x)` from `x = 2.4` on. Neither is proved; they are what the range shows.

## H2: what a photon is worth
`x*(x) − x`, the widening at which the photon-free minimum equals the full form's least value:

| x | 2.0 | 2.2 | 2.4 | 2.6 | 2.8 | 3.0 | 3.2 | 3.4 | 3.6 | 3.8 | 3.9 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| worth | 0.960 | 0.978 | 1.002 | 1.033 | 1.057 | 1.056 | 1.064 | 1.094 | 1.100 | 1.123 | 1.135 |

Forbidding the photon costs the same as losing between 0.96 and 1.14 units of level, over a range in which the minima fall
by nine orders of magnitude. The registered interval `[1.0, 1.5]` is missed below `x = 2.4` (0.96 to 0.99). In the
logarithmic variable the same widening is `0.39` at `x = 2` and `0.26` at `x = 3.9`; it is the level `x` itself, not the
window's length, in which the photon is worth about one unit.

## H3: the mechanism I proposed — not supported
Overlap of the full minimiser at `x` with the photon-free minimiser at `x + 1`: `0.643, 0.629, 0.621, 0.616` at
`x = 2.5, 3, 3.5, 4` (the same to four digits at both sizes). The next level's weakest photon-free window is not the lower
level's weakest window made photon-free. The two problems have nearly the same least value with different minimisers.

## Reading (mine)
* The relation between the photon and the widening is an exchange rate close to one, not an inequality at unit shift, and
  not an inheritance of one vector. Equal values with different vectors is what two problems related by a pairing show
  (partner forms sharing their low spectrum except for one mode); whether the lower eigenvalues beyond the least one also
  match is not measured here.
* For the open statement: `widen_core` is `PFLevel n ⟹ PFLevel (n+1)`. This run compares `λ_full(n)` with `λ_PF(n+1)`; to use
  it one would also need the full level from the photon-free one at the same level, which is the photon's own cancellation
  (`R ≤ −½`), measured and never proved.

## What the run does not say
Floating point on a finite basis (sizes 48 and 64 agree within 6% on every resolved value); nothing is proved; the range is
`x ≤ 4` for the full form. Nothing about RH.

## After the run (not registered; read from `data/results.json`; Tom: "why negative that says something", "we're excepting a level of quantization here as well")
* **What is an integer.** The pole-free form has exactly one negative direction at every level (this run, `photon_index`,
  `widen_budget`): the photon is one direction, and photon-free windows are a subspace of codimension one. By interlacing
  the photon-free minimum lies between the full form's first and second eigenvalues (C3).
* **A ratio that locks.** `λ_PF(x)` divided by the full form's second eigenvalue at the same level:
  `0.828, 0.685` at `x = 2, 2.5`; `0.6479, 0.6448, 0.6421, 0.6413, 0.6413, 0.6398, 0.6396, 0.6402, 0.6398, 0.6393, 0.6398` at
  `x = 3.0, 3.2, …, 5.0`, the same to four digits at basis sizes 48 and 64, while both numbers fall from `10⁻³` to `4·10⁻¹²`.
  From level 3.4 on the photon-free minimum is `0.640 ± 0.001` times the second eigenvalue of the full form. (At `x = 5.2`
  the two sizes differ, `0.6396` and `0.6423`: the floor.) If only the two lowest eigenvectors of the full form matter, this
  ratio is `c₀²/(c₀² + c₁²)` with `c₀, c₁` their pole moments, and `0.640` means `|c₁/c₀| = 0.750 ± 0.003`; that reading is
  mine and the two pole moments were not stored. Whether the value is exactly `16/25` cannot be decided from these digits.
* **What is not an integer.** The exchange rate with the level (`0.96` to `1.14`, drifting).
