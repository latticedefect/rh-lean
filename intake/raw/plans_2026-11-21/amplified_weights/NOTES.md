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
  leaves is a lift weight that depends on the form and on the lift's height. An example is `w_f(τ) = |Σ c_𝔫 λ_f(𝔫) N𝔫^{−iτ}|²`,
  still a square. It is not tested. In the level limit its cross terms survive only where `𝔫𝔪` is a square, so the primes' own
  frequency `log N𝔭` still averages out at fixed `c`.

## Not done

- `(√5)`: no Hecke matrix there, so no ideal of norm 5, 20, 25 in A1 and A4.
- Only the record's seven levels. Amplifier length `N𝔫 ≤ 31` (A6 to norm 64). Windows `x ≤ 11` as in `icosian_latch`.
- A quick test. Before it is cited it is repeated as an experiment (proposal, receipt).
