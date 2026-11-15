# ward_sections — results (run and written up 2026-11-14)

VERDICT: POS for H1 with every control passing (in the weight `|KΓℝ|²` the Ward-corrected Grassmann product converges: `J_σ(P)` falls at every step for every `σ` from 0.55 to 0.95, and after removing `log² P` its slope against `log P` is within 0.03 of `1 − 2σ` for `σ ≥ 0.7`); H2 SHORT (the door's certificate reaches height 6.74 at `P = 10⁶`, the first zero is at 14.13, the gain is about one unit of height per decade of `P`); H3 NOT by its registered rule (the raw product blows up for `σ ≤ 0.85`, to `10¹²³` at `σ = ½`, but is not monotone at `σ = 0.9` and falls at `0.95`).

Every number is in `data/results.json` and `tables.md`; the slopes and extrapolations are in `data/posthoc.json`.

## Controls
* **C0 (not in the proposal; added with the branch correction): PASS.** `exp(Ei)` by scipy's `E₁` against mpmath:
  `6·10⁻¹⁴`; the counterterm `exp(−E₁((s−1) log P))` against mpmath: `3·10⁻¹⁵`; its jump across `s = 1` at distance `10⁻⁷`:
  `3.3·10⁻⁶` (continuous).
* **C1 (the Lean inequality): PASS** in all 120 cases, Ward and raw: `|F_P(s)|² ≤ mass·D²` at the midpoints of the four
  strips, `t ∈ {0, 2, 5, 10, 14.1347, 20}`, five `P`. The largest ratio of the two sides is in `tables.md`.
* **C2 (Plancherel and the Lean decomposition): PASS.** For `S` the primes `≤ 2, 3, 5, 7` and `σ = 0.6, 0.8`, the
  `t`-integral of `|KΓℝ(ζ∏(1 − p^{−s}) − 1)|²` and the integral of `(Σ_{d | ∏S} μ(d) P(du) − ξ(u))² u^{2σ−1}` over the scale
  agree to `2·10⁻¹⁵` relatively in all eight cases. This is `RH.Sections.hasMellin_grass_sub_xi` checked through Plancherel.
* **C3 (grid): PASS.** `h → h/2`, `T → 70`: relative change `≤ 2.4·10⁻¹²` at every `P`, `σ = 0.6, 0.9`.
* **C4 (the 2026-10-22 run): PASS.** `0.591599` against `0.59160`.

## H1: the Ward-corrected product in the door's norm — POS
`J_σ(P)` at `P = 10², 10³, 10⁴, 10⁵, 10⁶`:

| σ | 10² | 10³ | 10⁴ | 10⁵ | 10⁶ | slope of `log J` | with `log² P` removed | `1 − 2σ` |
|---|---|---|---|---|---|---|---|---|
| 0.5 | 5.25e−2 | 4.17e−2 | 3.50e−2 | 2.72e−2 | 1.91e−2 | −0.110 | +0.129 | 0 |
| 0.55 | 2.14e−2 | 1.25e−2 | 7.91e−3 | 4.47e−3 | 2.13e−3 | −0.251 | −0.012 | −0.1 |
| 0.6 | 8.96e−3 | 3.93e−3 | 1.92e−3 | 8.15e−4 | 2.68e−4 | −0.381 | −0.142 | −0.2 |
| 0.7 | 1.66e−3 | 4.30e−4 | 1.33e−4 | 3.35e−5 | 5.48e−6 | −0.621 | −0.382 | −0.4 |
| 0.75 | 7.37e−4 | 1.48e−4 | 3.74e−5 | 7.33e−6 | 8.56e−7 | −0.734 | −0.495 | −0.5 |
| 0.8 | 3.32e−4 | 5.26e−5 | 1.08e−5 | 1.66e−6 | 1.39e−7 | −0.844 | −0.606 | −0.6 |
| 0.85 | 1.52e−4 | 1.91e−5 | 3.22e−6 | 3.89e−7 | 2.34e−8 | −0.953 | −0.714 | −0.7 |
| 0.9 | 7.03e−5 | 7.03e−6 | 9.78e−7 | 9.31e−8 | 4.04e−9 | −1.060 | −0.821 | −0.8 |
| 0.95 | 3.30e−5 | 2.64e−6 | 3.03e−7 | 2.27e−8 | 7.15e−10 | −1.166 | −0.927 | −0.9 |

Every `J_σ` falls at every step, so H1 is POS. The size is the one the zeros on the line give: `J_σ(P) ≈ c_σ P^{1−2σ}/log² P`
(the paper estimate of the disclosure), to within 0.03 in the exponent for `σ ≥ 0.7` and flatter near the line (0.55: −0.01
against −0.1; 0.6: −0.14 against −0.2). At `σ = ½` it still falls, slowly (no rule). This is the mean-square form of the
Bridge's Ward convergence in the weight in which the sections door measures distance; it agrees with the 2026-10-22 run and
tests the formulation, not RH (the weight sees `|t| ≲ 40`).

## H2: the certificate's reach — SHORT
`D² = J_a + J_b` and the largest `t` with `mass·D² < |KΓℝ(σ + it)|²`:

| strip | 10² | 10³ | 10⁴ | 10⁵ | 10⁶ | gain per decade | `P` to reach 14.13 (slope of all / of the last decade) |
|---|---|---|---|---|---|---|---|
| (0.60, 0.90) | 1.78 | 2.27 | 2.69 | 3.21 | 3.89 | 0.49, 0.43, 0.52, 0.68 | `10^24.7` / `10^20.8` |
| (0.55, 0.95) | 1.46 | 1.76 | 2.03 | 2.36 | 2.80 | 0.31, 0.26, 0.33, 0.44 | `10^37.5` / `10^30.5` |
| (0.70, 0.90) | 2.48 | 3.32 | 4.05 | 4.90 | 6.03 | 0.84, 0.72, 0.86, 1.13 | `10^15.0` / `10^13.1` |
| (0.75, 0.85) | 2.47 | 3.48 | 4.36 | 5.39 | 6.74 | 1.02, 0.87, 1.03, 1.35 | `10^12.8` / `10^11.4` |

The largest reach is 6.74 (strip (0.75, 0.85), `σ = 0.8`, `P = 10⁶`); the first zero is at 14.13 and on `σ = ½`, outside every
strip. The reach grows like a multiple of `log P`: `|Γℝ(σ + it)|²` falls like `e^{−πt/2}` while `D²` falls like a power of
`P`, so each decade of `P` buys about `(2/π)·|slope|·log 10` in height, one unit for the best strip. With the door and this
sequence, a height `T` costs `P` of the order of `e^{cT}`, `c ≈ 2` for the best strip. The extrapolations (after the run,
`posthoc.json`) put the first zero's height at `P` between `10¹¹` and `10¹³` for the narrowest strip tested.

## H3: the raw product — NOT (by the rule), with the blow-up where it was expected
`J_σ^raw(P)`: `σ = 0.5`: `2.6, 1.0·10⁴, 2.0·10¹⁴, 1.1·10⁴³, 1.1·10¹²³`; `0.6`: `0.64, 25, 1.8·10⁵, 1.5·10¹⁴, 3.7·10³⁴`;
`0.75`: `0.16, 0.37, 1.8, 31, 4.6·10³`; `0.85`: `0.085, 0.088, 0.12, 0.22, 0.49`; `0.9`: `0.074, 0.057, 0.056, 0.064, 0.082`;
`0.95`: `0.087, 0.051, 0.037, 0.031, 0.028`. The rule asked for an increase at every step for every `σ ≤ 0.9`; at `0.9` the
first two steps fall, so the rule gives NOT, and my registered expectation was wrong there. For `σ ≤ 0.85` the growth is
faster than any power (ratio `5.8·10³⁴` at `0.6`), as the earlier run found in its weight; at `0.95` the raw distance is
still falling at `10⁶`. In the scale variable the growth is not the pole's tail between `1/P` and `1` (a power of `P`): it
comes from the scales far below `1/P`, where the sieve's oscillation is weighted by `u^{2σ−3}`.

## What the run does not say
* Nothing about zeros beyond what is known: the weight confines the test to low height, and the certified points are far
  from the critical line and below the first zero.
* The Ward-corrected function is a limit of sections; the Lean door is for finite sections. The inequality used for the
  certificate is `mellin_bound` with Plancherel (control C1 checks it at points).
* No rate is proved; the slopes are measured on five values of `P`.

## After the run
`ws_posthoc.py` (arithmetic on `results.json`): the slopes with `log² P` removed, the gain per decade, the two extrapolations
of the table above. The last decade's slope is steeper than the average (−0.94 against −0.75 for the narrowest strip), so
the extrapolated `P` is uncertain by more than a factor of ten.
