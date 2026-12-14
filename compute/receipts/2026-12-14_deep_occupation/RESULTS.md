# deep_occupation — results (2026-12-14)

VERDICT: POSITIVE

The three questions came out as predicted, and none of the refutation conditions was met:
- at depth the shortcut `θ^n` fails the `n`-tag test exactly where its slope is below `n d_p`;
- it passes where the slope reaches `n d_p`;
- the separated product passes everywhere.

Two details of the hypothesis were wrong; they are listed below.

## Slopes at depth (`K` = 21965 at p = 2, 17445 at p = 3)

| p | n | min v/k of θ^n | growth of v on [K/2, K] | n d_p |
|---|---|---|---|---|
| 2 | 1 | 0.250061 | 0.250023 | 0.25 |
| 2 | 2 | 0.500061 | 0.500137 | 0.50 |
| 2 | 3 | 0.250061 | 0.249932 | 0.75 |
| 2 | 4 | 1.000061 | 1.000182 | 1.00 |
| 3 | 1 | 0.222298 | 0.222343 | 0.2222 |
| 3 | 2 | 0.222298 | 0.222343 | 0.4444 |
| 3 | 3 | 0.333410 | 0.333314 | 0.6667 |
| 3 | 4 | 0.222298 | 0.222458 | 0.8889 |

Dwork's slope `(p−1)/p²` is reached to `6·10⁻⁵` at these depths. At `K = 20p²` (`tag_pressure`) it was `0.2656` and
`0.2284`.

Read across `n`:
- **`p ∤ n`:** the shortcut's slope is the one-tag slope, `d_p`.
- **`p = 2`, `n = 2, 4`:** the slope is `n d_p` exactly. Raising to a power of 2 at `p = 2` multiplies the slope.
- **`p = 3`, `n = 3`:** the slope is only `d_p·3/2 = 1/3`, half of `3 d_p`.

## The test at depth

Grid: `a ∈ {0.5, 0.1, 0.03, 0.01, 0.003, 0.001}`, `λ ∈ {1, 0.1, 0.01}`; 18 points per `(p, n)`, mean quantum number of
the shortcut `⟨d⟩` from 0.5 to 364.

| p | n | slope < n d_p | shortcut fails | passes | separated below G(a + nμ_p) | ⟨d⟩ where failures begin | largest excess |
|---|---|---|---|---|---|---|---|
| 2 | 1 | no | 0 | 18 | 18/18 | — | — |
| 2 | 2 | no (equal) | 0 | 18 | 18/18 | — | — |
| 2 | 3 | yes | 13 | 5 | 18/18 | between 2.39 and 2.70 | 0.813 |
| 2 | 4 | no (equal) | 0 | 18 | 18/18 | — | — |
| 3 | 1 | no | 0 | 18 | 18/18 | — | — |
| 3 | 2 | yes | 10 | 8 | 18/18 | between 1.87 and 7.10 | 0.503 |
| 3 | 3 | yes | 10 | 8 | 18/18 | between 1.51 and 6.44 | 0.543 |
| 3 | 4 | yes | 18 | 0 | 18/18 | at every point (from 0.49) | 1.104 |

- **The shortcut carries exactly one tag at every point.** It stays below the one-tag pressure `G(a + μ_p)` in all 144
  rows.
- **`(2, 3)` and `(3, 2)` fail once enough quanta are occupied.** These are the two cases that passed in `multi_tag`
  (`a ≥ 0.5`).
- **`(3, 3)`, which passed in `multi_tag` as "`p ∣ n`", also fails at depth.** Its slope is half of what three tags need.
- **`(2, 2)` and `(2, 4)` pass at every depth.** Their slope equals `n d_p`.

**The excess `L_sh − G(a + nμ_p)` grows as `a` falls.** At `(2, 3)`:

| λ | a = 0.1 | 0.03 | 0.01 | 0.003 | 0.001 |
|---|---|---|---|---|---|
| 1 | below (passes) | below (passes) | 0.017 | 0.026 | 0.029 |
| 0.1 | 0.10 | 0.35 | 0.59 | 0.75 | 0.81 |
| 0.01 | 0.017 | 0.08 | 0.23 | 0.52 | 0.78 |

It levels off at `λ = 1` and `λ = 0.1`, and is still rising at `λ = 0.01`. Heuristically, in the limit `a = 0` it heads
toward `log(n d_p/slope)`: `log 3 = 1.10` at `(2, 3)`, `log 4 = 1.39` at `(3, 4)`. At `(3, 4)`, `λ = 0.1`, the measured
excess is `0.90, 1.05, 1.10` at `a = 0.01, 0.003, 0.001`.

## Corrections to the hypothesis

- **"Failures appear once `⟨d⟩` is well above `p²`" is wrong.** They begin at `⟨d⟩` of order `p`: between 2.4 and 2.7 at
  `p = 2`, and below 7.1 at `p = 3`. That is as soon as degrees `d ≥ p` are occupied, where the valuation stops being
  `d/(p−1)`.
- **"…and then settles" holds at `λ ≥ 0.1` only.** At `λ = 0.01` the excess is still rising at the smallest `a`.

## Reading

At depth, the shortcut's failure is visible in the pressure at `p = 2` and `p = 3` too, not only in its slope:
- one phase raised to a power carries one tag;
- `n` separated factors carry `n` tags (`RH.TensorPhysics.local_le_shifted_tags`).

The one apparent exception is the powers of `p` at `p = 2`, where `θ^{2^j}` has slope `2^j d_p`. In the band, OpenAI's
tags sit at primes `p ≈ X`, far above `m ≤ √X`, so the multiplicity `m` is never a multiple of a band prime.
