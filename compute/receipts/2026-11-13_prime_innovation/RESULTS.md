# prime_innovation — results (2026-11-13)

VERDICT: MIXED — H1 positive; H2 inconclusive (the 1% pinning holds from n = 7 on at spacing 0.004 and from n = 4 on at 0.008, not at smaller n); H3 and H4 hold as measured (27 of 27 and 15 of 15 intervals closed even above and odd below; slope −0.139) and are inconclusive by the registered rule, because control C4 failed as registered

## Controls
* C1 (the evaluator): the lag-space column against the stored frequency-space column of `weil_levinson`:
  max `|T − stored|/T(0)` = `2.3·10⁻¹³` (δ = 0.05), `3.6·10⁻¹³` (δ = 0.1); bound `10⁻⁷`. PASS.
* C2 (the old controls, δ = 0.05, dps 150): comb × 1.01 first `E_k ≤ 0` at `k = 15` (`γ = 1.495`), primes {2, 3} only at `k = 30`
  (`γ = −76.15`), comb × 0.99 at `k = 17` (`γ = −3.643`). PASS.
* C3 (precision): δ = 0.008 at dps 300 against dps 150: every `γ_k` and every `h_n` identical to the 30 (12) digits stored. PASS.
* C4 (the bisection against the old run's number): at `n = 5`, δ = 0.05 (block lags 29–36), `h = 6.79·10⁻⁸`; the registered
  reference was `2.5·10⁻⁴` within a factor 3. **FAIL as registered.** The reference was the single-lag value `E_29/A(0)`; the
  interval through the block is the intersection of the constraints at its eight lags and is 3700 times narrower. Check added
  after the run (`compute/sage/prime_innovation/check_interval.py`, not registered): the eigenvalues of the 37 × 37 Toeplitz
  matrix through lag 36 at dps 150: `λ_min/T(0)` = `+4.8·10⁻¹²` at `c⁺ − 0.1h` and `−6.5·10⁻¹²` at `c⁺ + 0.1h`, bottom
  eigenvector even; `+2.3·10⁻¹¹` at `c⁻ + 0.1h` and `−2.5·10⁻¹¹` at `c⁻ − 0.1h`, bottom eigenvector odd (`+1.4·10⁻¹¹`, even, at
  the true weight). The bisection and the sector reading are confirmed by an independent method; by the registered rule the
  parts that use the bisection (H2, H3, H4) are inconclusive.

## H1 (the float picture is real): POSITIVE
At δ = 0.05 the high-precision `γ_k` (dps 150) differ from the stored float64 ones by at most `3.6·10⁻⁵` for `x_k ≤ 8.58`
(bound `10⁻³`) and by at most `0.012` over all 76 lags (bound `0.05`); at δ = 0.1 by at most `0.0029`. The reflection
coefficients of `weil_levinson` were right throughout its range.

## H2 (prediction): INCONCLUSIVE
The true weight is inside `(c_n⁻, c_n⁺)` at every position of both grids (ζ's form is positive on the spans), and at the
non-integer positions `|ĉ| ≤ h`. The registered bound `h ≤ 10⁻² · max(c, n^{−1/2})` fails at `n = 3, 4, 5, 6` and at `3.5, 6.5`
(δ = 0.004: 47%, 11%, 1.2%, 1.8%, 21%, 1.5%) and at `n = 3` and `3.5` (δ = 0.008: 6.4%, 2.8%); it holds at every `n ≥ 7`
(δ = 0.004) and every `n ≥ 4` (δ = 0.008). The refutation (`> 10%` at some `n ≥ 5`, δ = 0.004) does not occur.

δ = 0.004 (lags to `log 25`, 805 lags, dps 150; `E_last/T(0) = 4.29·10⁻³`):

| position | true weight `c` | `ĉ − c` | `h` | `h / max(c, n^{−1/2})` | `p` | upper / lower end | margin kept | largest abs γ |
|---|---|---|---|---|---|---|---|---|
| 2 | 0.490129 | -0.235 | 1.05 | 1.5 | +0.224 | even / odd | 0.976 | 0.127 |
| 3 | 0.634284 | -0.0794 | 0.296 | 0.47 | +0.268 | even / odd | 0.957 | 0.123 |
| 4 | 0.346574 | -0.0137 | 0.0555 | 0.11 | +0.247 | even / odd | 0.942 | 0.115 |
| 5 | 0.719763 | -0.00208 | 0.00851 | 0.012 | +0.245 | even / odd | 0.892 | 0.188 |
| 6 | 0 | -0.00212 | 0.00743 | 0.018 | +0.286 | even / odd | 0.878 | 0.143 |
| 7 | 0.735485 | -0.000622 | 0.00283 | 0.0038 | +0.220 | even / odd | 0.874 | 0.199 |
| 8 | 0.245065 | -0.000535 | 0.00241 | 0.0068 | +0.222 | even / odd | 0.889 | 0.163 |
| 9 | 0.366204 | -0.000108 | 0.000939 | 0.0026 | +0.115 | even / odd | 0.902 | 0.181 |
| 10 | 0 | -5.53e-05 | 0.000848 | 0.0027 | +0.065 | even / odd | 0.903 | 0.174 |
| 11 | 0.722993 | +2.56e-05 | 0.000506 | 0.0007 | -0.051 | even / odd | 0.918 | 0.225 |
| 12 | 0 | +3.58e-05 | 0.000282 | 0.00098 | -0.127 | even / odd | 0.926 | 0.159 |
| 13 | 0.711389 | +4.04e-05 | 0.000208 | 0.00029 | -0.194 | even / odd | 0.914 | 0.201 |
| 14 | 0 | +3.7e-05 | 0.00025 | 0.00094 | -0.148 | even / odd | 0.936 | 0.147 |
| 15 | 0 | +2.09e-05 | 8.92e-05 | 0.00035 | -0.235 | even / odd | 0.927 | 0.136 |
| 16 | 0.173287 | +1.21e-05 | 7.21e-05 | 0.00029 | -0.168 | even / odd | 0.921 | 0.146 |
| 17 | 0.687155 | +1.18e-05 | 6.64e-05 | 9.7e-05 | -0.177 | even / odd | 0.933 | 0.126 |
| 18 | 0 | +8.45e-07 | 6.85e-05 | 0.00029 | -0.012 | even / odd | 0.946 | 0.134 |
| 19 | 0.675501 | +1.51e-06 | 3.11e-05 | 4.6e-05 | -0.048 | even / odd | 0.915 | 0.193 |
| 20 | 0 | -3.21e-06 | 6.24e-05 | 0.00028 | +0.052 | even / odd | 0.948 | 0.136 |
| 21 | 0 | -1.31e-06 | 1.99e-05 | 9.1e-05 | +0.066 | even / odd | 0.919 | 0.173 |
| 22 | 0 | -4.4e-06 | 3.26e-05 | 0.00015 | +0.135 | even / odd | 0.911 | 0.173 |
| 23 | 0.653796 | -4.78e-06 | 3.11e-05 | 4.8e-05 | +0.154 | even / odd | 0.907 | 0.166 |
| 24 | 0 | -3.96e-06 | 1.7e-05 | 8.3e-05 | +0.232 | even / odd | 0.897 | 0.159 |
| 2.5 | 0 | -0.14 | 0.506 | 0.8 | +0.277 | even / odd | 0.971 | 0.061 |
| 3.5 | 0 | -0.032 | 0.115 | 0.21 | +0.278 | even / odd | 0.953 | 0.084 |
| 6.5 | 0 | +0.0011 | 0.00586 | 0.015 | -0.188 | even / odd | 0.962 | 0.090 |
| 10.5 | 0 | +2.93e-05 | 0.000892 | 0.0029 | -0.033 | even / odd | 0.952 | 0.100 |

δ = 0.008 (lags to `log 13`, 321 lags, dps 150 and 300; `E_last/T(0) = 3.76·10⁻³`):

| position | true weight `c` | `ĉ − c` | `h` | `h / max(c, n^{−1/2})` | `p` | upper / lower end | margin kept | largest abs γ |
|---|---|---|---|---|---|---|---|---|
| 2 | 0.490129 | -0.153 | 0.459 | 0.65 | +0.333 | even / odd | 0.949 | 0.139 |
| 3 | 0.634284 | -0.0172 | 0.0407 | 0.064 | +0.422 | even / odd | 0.848 | 0.211 |
| 4 | 0.346574 | -0.00109 | 0.00284 | 0.0057 | +0.384 | even / odd | 0.776 | 0.227 |
| 5 | 0.719763 | +5.39e-05 | 0.000483 | 0.00067 | -0.112 | even / odd | 0.898 | 0.234 |
| 6 | 0 | +6.43e-05 | 0.000485 | 0.0012 | -0.133 | even / odd | 0.902 | 0.162 |
| 7 | 0.735485 | -1.09e-05 | 0.000106 | 0.00014 | +0.103 | even / odd | 0.840 | 0.256 |
| 8 | 0.245065 | -3.77e-05 | 0.000137 | 0.00039 | +0.274 | even / odd | 0.857 | 0.219 |
| 9 | 0.366204 | -1.79e-05 | 5.29e-05 | 0.00014 | +0.337 | even / odd | 0.775 | 0.258 |
| 10 | 0 | -1.62e-05 | 4.14e-05 | 0.00013 | +0.391 | even / odd | 0.772 | 0.269 |
| 11 | 0.722993 | -4.64e-06 | 2.17e-05 | 3e-05 | +0.214 | even / odd | 0.775 | 0.276 |
| 12 | 0 | -1.62e-07 | 1.17e-05 | 4.1e-05 | +0.014 | even / odd | 0.765 | 0.316 |
| 2.5 | 0 | -0.0598 | 0.145 | 0.23 | +0.411 | even / odd | 0.890 | 0.122 |
| 3.5 | 0 | -0.00645 | 0.0147 | 0.027 | +0.439 | even / odd | 0.811 | 0.190 |
| 6.5 | 0 | -5.19e-05 | 0.000314 | 0.0008 | +0.165 | even / odd | 0.801 | 0.244 |
| 10.5 | 0 | +1.11e-05 | 3.55e-05 | 0.00012 | -0.312 | even / odd | 0.771 | 0.276 |

Read: at δ = 0.004 the lags below 23 give its weight as `0.653791 ± 3.1·10⁻⁵` (true `0.653796`); those below 24 give
`−4·10⁻⁶ ± 1.7·10⁻⁵` (24 is not a prime power). At δ = 0.008 the lags below 11 give `0.722988 ± 2.2·10⁻⁵` (true `0.722993`),
those below 12 give `−1.6·10⁻⁷ ± 1.2·10⁻⁵`.

## H3 (sectors): holds as measured (inconclusive by the rule)
Upper end closed by the even sector and lower end by the odd sector at 23 of 23 integers and 4 of 4 non-integer positions
(δ = 0.004), 11 of 11 and 4 of 4 (δ = 0.008), and at `n = 5`, δ = 0.05 (there also by eigenvectors, C4).

## H4 (sharpening): holds as measured (inconclusive by the rule)
`log₁₀ h_n` against `n` on `5 ≤ n ≤ 24`, δ = 0.004: slope `−0.139` per unit `n` (`h_5 = 8.5·10⁻³`, `h_24 = 1.7·10⁻⁵`); on
`5 ≤ n ≤ 12`, δ = 0.008: `−0.234` (`4.8·10⁻⁴` to `1.2·10⁻⁵`).

## Reported (no rule)
* Where the true weight sits: `p_n ∈ [−0.235, +0.286]` (δ = 0.004; positive at 14 of 23 integers), `[−0.133, +0.422]`
  (δ = 0.008). At its entry the true weight is in the middle of its interval at every integer; it is never near an end.
* The interval depends on how far the block reaches past `log n` (the block is `±4δ` in lag, so the window reaches level
  `≈ n e^{8δ}`): at `n = 5`, `h = 8.5·10⁻³` (δ = 0.004, to level 5.2), `4.8·10⁻⁴` (δ = 0.008, to 5.4), `6.8·10⁻⁸` (δ = 0.05,
  to 7.39); at every common position the δ = 0.008 interval is 2 to 27 times narrower than the δ = 0.004 one. The weight of a
  prime is pinned by the lags that come after it, and more sharply the further the window extends.
* Per step: from lag 3 on every `|γ_k| ≤ 0.225` (δ = 0.004); each block of eight lags keeps 87–95% of the margin (`n ≥ 5`);
  the whole stretch to level 25 keeps `E/T(0) = 4.3·10⁻³`. `γ_k > 0` at 599 of 804 lags.

## After the run (post hoc, from the stored `γ_k`; not registered)
* Margin lost (`−Σ log(1 − γ_k²)`) in the block of an integer against the block of the half-integer above it, δ = 0.004:
  for `5 ≤ n ≤ 11` the integer blocks lose `0.086–0.135` and the half-integer blocks `0.039–0.070`, the composites 6
  (`0.130`) and 10 (`0.102`) like the prime powers; for `12 ≤ n ≤ 23` there is no contrast (integers `0.053–0.097`,
  half-integers `0.069–0.105`). Means over `5 ≤ n ≤ 23`: prime powers `0.098`, composites `0.082`, half-integers `0.076`. The
  integer blocks are 39% of the lags from `log 5` on and carry 50% of the loss. Two composites below 12 and a contrast that
  fades: an observation to test, not a finding.

* The two spacings against each other (2026-11-13, at the reassessment; from the stored `rows` and `g`):
  the half-width, the position and the per-step coefficients are not stable between spacing 0.008 and 0.004, so they are
  quantities of the discretisation, not of the form. `h_n(0.004)/h_n(0.008)` is `2.3` at `n = 2`, `7.3` at 3, `17.6` at 5,
  `26.7` at 7, `24.1` at 12 (15 common positions; the finer spacing has the wider interval). The position `p_n` changes
  size and sign: `n = 5`: `−0.112` against `+0.245`; `n = 10`: `+0.391` against `+0.065`; `n = 12`: `+0.014` against
  `−0.127`. The largest `|γ_k|` over `5 ≤ x < 8` is `0.412, 0.649, 0.256, 0.199` at spacing `0.1, 0.05, 0.008, 0.004`:
  the coefficients shrink as the spacing does, so "every `|γ_k| ≤ 0.225`" says the grid is fine, not that the step has
  room. What does not depend on the spacing: the true weight is inside its interval (this is positivity of `ζ`'s form on
  the span, restated, nothing more), and the even sector closes the top and the odd the bottom at both spacings.

## Not established
The dependence of `h_n` on the level the window reaches (three values at `n = 5`, from three spacings, not a designed scan); the
contrast between integers and half-integers beyond `n = 11`; anything above level 25 or at a spacing below 0.004; any statement
that does not depend on the bump (cubic B-spline) and the spacing.
