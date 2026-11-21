# amplified_weights — squared weights on the Brandt forms against the deficit, on the icosian levels (2026-11-21, quick test)

Tom: "The amplified weights are the next thing to test: each form weighted by a square, w_f = |Σ c_n λ_f(n)|², which keeps
every term nonnegative. My reading is that plain weights only reproduce the smooth part of ζ's deficit. Squared weights
averaged over levels can put ζ's prime terms back in, which is what the frozen shape says is missing"; "we've using the icosians".

## Looked up first

- `plans_2026-11-20/icosian_latch/` (the setup used here, verbatim): Eichler orders of the icosian ring at the inert levels
  `l = 47 … 257`, Hecke prime `(2)`, ζ_K's deficit `D_K = Σ_γ 16 sin²(γ log 4) ĝ²`; W0 spread 2.65, W1 (lifts weighted by ζ_K's
  smooth zero density) 1.29, both frozen from `h = 38` to 1102.
- `plans_2026-11-20/latch_battery/` (ζ at `q = 2`, levels 101 … 2003): W0 8.0, W1 2.08, W2 (weights `12 − t₃²`) 8.0,
  W3 (partial Euler product at the centre) 8.8, all frozen. W2 and W3 are plain weights, not squares.
- `plans_2026-11-20/latch_levels/NOTES.md`: the latch at one level reads only the comb at the multiples of `log q`; the
  prime-sum part is in the level index. `plans_2026-11-21/level_pencil/`: traced pencils are dominated by their mass part.
  `plans_2026-11-21/tower_doors/NOTES.md`: the icosian frozen shape, the door's input `tower_input_iff_rh`.
- Amplifiers in the record: `research/sage_2026-10-24/brandt_lp` (an amplifier inside the Brandt LP for OpenAI's probe; a
  bound's exponent θ, not the deficit's shape); `LIVE_PROOF.md`, the spectral large sieve over the Brandt eigenbasis
  (Deshouillers–Iwaniec), never run against the deficit. No squared weight had been run against the deficit. `compute/INDEX.md`
  was searched for amplif / large sieve / mollif only (no hit); its other runs were not read.

## Test

`scratch/icosian_amplified.py` (`.out`, `.json`, Hecke data cached in `icosian_hecke.json`; 1378 s on 14 processes). New: the
Brandt matrices at `(3)` (inert, norm 9) and at both primes above 11, 19, 29, 31 (generators from
`compute/sage/icosian_167/run_brandt.sh`), one orthonormal eigenbasis of the symmetrised matrices, photon removed,
`λ_f(𝔫) = a_f(𝔫)/√N𝔫` on the ideals of `ℤ[φ]` built from those ten primes. Amplifiers over the twelve ideals of norm `≤ 31`
(`1, (2), (4), (3)`, the eight split primes):

- A1 `c = 1`; A2 `c_𝔫 = Λ_K(𝔫)/√N𝔫` (ζ_K's prime coefficients); A3 Iwaniec's `(Σ_𝔭 λ(𝔭))² + (Σ_𝔭 λ(𝔭²))²` over the ten primes;
  A4 `c_𝔫 = N𝔫^{−1/2}` (the centre); A5 `c = 1` on `𝔫` prime to `(2)`; A6 `c = 1` on `1, (2), (4), (8)`.

Each with `r0 = 1` (W0) and `r1` the smooth density (W1). Score as in `icosian_latch`: spread `max/min` of `D_B/D_K` over the
windows `x = 2, 2.5, 3, 4, 5, 7, 11` (1 = the latch's input met there), per level and for the average over the levels
`Σ_l D_B(l, x)/Σ_f w_f(l)`, and over 30 windows `2 ≤ x ≤ 11` for the average.

The bound for every weighting: a form enters `D_B` only through its angle `θ_f` at `(2)`. So any nonnegative weights on forms, at
any levels and averaged over any levels, give `D_B(x) = ∫ 16 sin²θ G_x(θ) dν(θ)` for a positive measure `ν` on `[0, π]`. An LP
gives the least spread over every such `ν`. It is run against `D_K`, against `D_K` without the terms of the primes other than
`(2)` (`D_two`), and against the archimedean part alone (`D_arch`).

Controls: D_K against `icosian_latch.json` 1.4·10⁻¹⁶; A0 against its W0/W1 at all seven levels 6.4·10⁻⁹; lift sums against
Poisson 1.2·10⁻⁷; at every level the mass `(l² + 1)/60` exact, row sums `N𝔭 + 1`, Eichler symmetry exact, commutators
`≤ 7·10⁻¹⁵`, eigenbasis residual `≤ 7·10⁻¹⁰`, every cusp `|a(𝔭)| ≤ 2√N𝔭` (largest ratio 0.999996).

## Numbers (icosian, `q = (2)`)

| weights | r | spread per level, `h = 38 … 1102` | average over levels, 7 windows | the same, 30 windows |
|---|---|---|---|---|
| A0 `w = 1` | r1 | 1.291 … 1.298 | 1.295 | 1.501 |
| A1 flat | r1 | 1.389 … 1.457 | 1.408 | 1.447 |
| A2 `Λ_K/√N` | r1 | 1.311 … 1.380 | 1.329 | 1.481 |
| A3 Iwaniec | r1 | 1.286 … 1.351 | 1.301 | 1.497 |
| A4 centre | r1 | 1.532 … 1.563 | 1.543 | 1.603 |
| A5 prime to (2) | r1 | 1.287 … 1.323 | 1.302 | 1.497 |
| A6 (2)-powers | r1 | 1.860 … 1.900 | 1.884 | 2.135 |
| A0 … A6 | r0 | 2.51 … 2.91 (A0 2.653) | 2.52 … 2.89 | same |

| least spread over every positive `ν` | 7 windows | 30 windows |
|---|---|---|
| r1, against `D_K` | 1.282 | 1.441 |
| r1, against `D_two` (primes other than `(2)` removed) | 1.053 | 1.061 |
| r1, against `D_arch` | 1.031 | 1.032 |
| r0, against `D_K` / `D_two` / `D_arch` | 2.489 / 1.901 / 2.039 | the same |
| any weights on the 1101 forms of level 257 (r1 / r0) | 1.282 / 2.489 | |

D_K's parts at `x = 2, 5, 11`: archimedean 71436, 3634, 799; the `(2)`-terms 5344, 225, 150; the other primes 3129, −701, −202.

The same test on ζ at `q = 2` (`scratch/amplified.py`, `.out`, every prime level 101 … 2003, 23030 forms, amplifiers of length 31
over `n`): equal weights 2.08 (r1). The amplifiers give 2.03 … 3.00, frozen in the level. The floor over every `ν` is 1.78 on 8
windows and 3.01 on 37. With the odd primes' terms removed the floor is 1.48 and 1.56.

## Reading

- **No weighting of forms reaches ζ_K's prime terms.** The best any nonnegative weighting can do is 1.28 on the seven windows,
  against 1.295 for equal weights. Squared and averaged over levels, the weights land between 1.30 and 1.88 (per level 1.286 …
  1.900). Every one is frozen in the level, like the plain weights before them.
- **What is missing is exactly the primes other than `(2)`.** Remove their terms from `D_K` and the floor falls to 1.05. The
  archimedean part alone gives 1.03. So the first half of the reading holds: plain weights carry the smooth part. The second
  half does not: a weight on the forms changes only the law of `θ_(2)`. A form's lifts are periodic in `τ` with period
  `2π/log 4`, so the only frequencies a weighting can add to `D_B` are the multiples of `log 4` (with `r1`, modulated by the
  slowly varying density). ζ_K's other terms sit at `log 9`, `log 11`, `log 19`, ….
- **Why the amplifier's primes drop out.** In the level limit the forms' angles at different primes are independent (the
  product of the local Plancherel laws). So an amplifier prime to `(2)` factors out of every window: A5 is within 0.01 of A0 from
  level 97 on (0.03 at level 47). Only the `(2)`-part of an amplifier reshapes `θ_(2)`'s law, and A6 makes it worse (1.88).
- **Exact, on the windows `x ≤ 4`.** With `r0` the lift sum is `2 log 4 · ‖g_x‖²` whatever `θ` is (Poisson; the autocorrelation
  `g_x * g_x` lives in `|u| < log x ≤ log 4`). So on those windows `D_B/D_K ∝ ‖g_x‖²/D_K(x)` for every weighting of forms at
  every level. The four normalised values `0.564, 0.794, 0.746, 0.944` are the same in every row of `.out`. For `x ≤ 11` with `r0`
  the deficit reads two numbers of the window, `a_x(0)` and `a_x(log 4)`.
- **On the route.** `hconv` (`RH.HconvCore.hconv_iff_rh`) asks for deficits converging to ζ's on every pole-free window. On this
  lift realisation, weights on forms cannot meet it, at any levels and averaged over any levels. The one knob the realisation
  leaves is a lift weight that depends on the form and on the lift's height. That is tested below.

## The amplifier at the lift's height (Tom: "Yes, test it")

`scratch/lift_amplifier.py` (`.out`, `.json`; 505 s, Hecke data from `icosian_hecke.json`). Each lift `τ` of a form carries
`W_f(τ) = |Σ c_𝔫 λ_f(𝔫) N𝔫^{−iτ}|²`, still a square. Over the 16 ideals of norm `≤ 64` (the twelve above with `(8)`, `(6)`,
`(2)·11a`, `(2)·11b`), `D_B = cᵀ M_x c` with `M_x(𝔫, 𝔪) = Σ_f (16 − t_f²) λ_f(𝔫) λ_f(𝔪) F_x(θ_f, log(N𝔫/N𝔪))`, where
`F_x(θ, ℓ)` is the lift sum of `r ĝ_x² cos(ℓτ)` (44 frequencies). The lifts now carry `log 9`, `log 11`, …. An SDP (cvxopt) gives
the least spread over every sum of squares, plain (`C_plain ⪰ 0`) and at the lift's height (`C_lift ⪰ 0`).

Controls: Poisson at four frequencies, `F = 2L Σ_m cos(mθ) (a(mL − ℓ) + a(mL + ℓ))/2`, 1.3·10⁻⁷; the plain amplifiers from the
quadratic forms against the per-level spreads above, 7.5·10⁻¹⁵; the quadratic form against the same weight lift by lift, 1.5·10⁻⁹.

| named weight at the lift's height (r1) | per level | average over levels, 7 windows |
|---|---|---|
| L1 `c = 1` | 1.280 … 1.329 | 1.297 |
| L2 `Λ_K/√N` | 1.281 … 1.328 | 1.296 |
| L4 `N^{−1/2}`: `|partial L(f, ½ + iτ)|²` | 1.282 … 1.307 | 1.295 |
| L3 Iwaniec | 1.288 … 1.370 | 1.306 |
| L5 `|L_P(f, ½ + iτ)|²`, Euler product over the ten primes | 1.281 … 1.360 | 1.300 |
| L6 `|1/L_P(f, ½ + iτ)|²`, the mollifier | 1.239 … 1.417 | 1.293 |
| L7, L8: L5, L6 without `(2)` | 1.248 … 1.401 | 1.304, 1.298 |

Equal weights give 1.295.

| least spread, every sum of squares (r1, 7 windows, against `D_K`) | plain | at the lift's height | both |
|---|---|---|---|
| level 47 (`h = 38`) | 1.2839 | 1.1777 | 1.1760 |
| level 67 (76) | 1.2839 | 1.2336 | 1.2336 |
| level 97 (158) | 1.2841 | 1.2668 | 1.2663 |
| level 127 (270) | 1.2842 | 1.2745 | 1.2612 |
| level 167 (466) | 1.2841 | 1.2733 | 1.2703 (solver status unknown) |
| level 227 (860) | 1.2841 | 1.2858 | 1.2779 |
| level 257 (1102) | 1.2842 | 1.2878 | 1.2808 |
| average over the seven levels, `Σ_l D_B/h_l` | 1.2842 | 1.2635 | 1.2592 |
| the same against `D_two` / `D_arch` | 1.0546 / 1.0378 | 1.0613 / 1.0257 | 1.0369 / 1.0246 |

On 30 windows the average gives 1.442, 1.474 and 1.429 (against `D_two`, 1.04 for both). With `r0` the both-blocks floor is
2.448 (plain 2.489).

The largest cross term between ideals with different odd parts, relative to the diagonal (`x = 11`, r1), by level:
0.183, 0.115, 0.053, 0.019, 0.012, 0.005, 0.006. That is between `4/h` and `9/h` (`(h − 1)` times it: 6.8, 8.6, 8.3, 5.1, 5.6,
4.3, 6.6).

Reading:

- **It reaches the other primes only at small levels, and less as the level grows.** Squares at the lift's height bring the
  floor to 1.176 at `h = 38`, below what any weight on forms reaches (1.284). It climbs back as the level grows: 1.234, 1.266,
  1.261, 1.270, 1.278, 1.281 at `h = 1102`. The named choices made without the zeros sit at 1.29 to 1.31 on average, the same
  as equal weights. That includes `|partial L(f, ½ + iτ)|²`, the Euler product at the lift and its mollifier.
- **The reason is the one predicted.** A frequency `log(N𝔫/N𝔪)` other than a multiple of `log 4` comes with
  `Σ_f λ_f(𝔫') λ_f(𝔪')` for different odd parts `𝔫' ≠ 𝔪'`. That sum is the cusp trace of a Brandt matrix at a non-square ideal,
  with no mass term. So it stays bounded while `h` grows, and relative to the diagonal it falls like `1/h` (measured 4/h to 9/h).
  As the level grows the forms' angles at different primes become independent, and the odd moments of each `λ(𝔭)` vanish.
  Only the multiples of `log 4` survive, which the plain weights already reach.
- **Averaging over levels does not keep it.** `Σ_l D_B/h_l` gives 1.259 because the small levels' cross terms are in it. Any
  average that gives the large levels their share tends to 1.284. What a cross term carries is the elliptic part of the trace
  formula: class numbers with the level's local symbols, the coins of `latch_levels`. Keeping it means cancelling the mass term,
  and `level_pencil` found the mass part strictly positive for every Hecke combination. So nonnegative level weights cannot
  cancel it.
- **The gap is the same as for the plain weights.** Against `D_two` (other primes removed) the floor is 1.04; against `D_K` it is
  1.26 to 1.28. With the ten primes and norms to 64, the squares at the lift's height do not put the other primes' terms back in
  at large level.

## Not done

- `(√5)`: no Hecke matrix there, so no ideal of norm 5, 20, 25 in A1 and A4.
- Only the record's seven levels. Amplifier length `N𝔫 ≤ 31` (A6 to norm 64; the lift-height SDP to norm 64). Windows `x ≤ 11` as
  in `icosian_latch`.
- The lift-height SDP's dictionary is 16 ideals. Longer amplifiers, and level weights other than `1/h_l`, are not tried.
- A quick test. Before it is cited it is repeated as an experiment (proposal, receipt).
