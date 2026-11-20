# latch_battery — five choices of Brandt forms and weights, made without the zeros, against ζ's deficit (2026-11-20, quick test)

Tom, 2026-11-20: "why would you not test a bunch of stuff", "yes that sounds good". The open input of the pinned latch
(`RH.PinnedLatch.riemannHypothesis_of_pinned_limit`, `hconv`) is pinned deficits converging to ζ's deficit at `q = 2` on every
pole-free window; one scale per level is allowed, so a choice is scored by the spread `max/min` over windows of `D_B/D_ζ`
(1 = the latch's input met). `scratch/battery.py` (`.out`, `.json`; `born_exact` helpers, `born_deficit`'s windows; eight
windows `x = 2 … 17`, levels `p = 101 … 2003`, 1148 s on 15 processes).

| choice | spread | with the level |
|---|---|---|
| W0 every cusp form, weight 1, all lifts | 8.0 | frozen from `p = 263` |
| W1 lifts weighted by the smooth zero density `log(τ/2π)/2π` | 2.08 | frozen from `p = 101` |
| W2 forms weighted by the Hecke-3 deficit `12 − t₃²` | 8.0 | frozen |
| W3 forms weighted by the partial Euler product at the centre over `p = 2, 3` | 8.8 | frozen |
| W4 rational forms only | — | 0–3 such forms per level |

Reading: the smooth density (Riemann–von Mangoldt) carries the deficit's main term, spread 8 → 2.1; what is left is the
zeros' fluctuation (the prime-sum part of ζ's deficit), and none of these choices moves it as the level grows. W1 per window at
`p = 2003`, normalised: 0.89, 0.79, 0.85, 0.81, 0.84, 1.08, 1.10, 1.65 (`x = 2 … 17`).
