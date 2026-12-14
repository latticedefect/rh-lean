# tag_pressure — results (2026-12-14)

VERDICT: POSITIVE

All three parts came out as the proposal said. No refutation, no stop.

The two inequalities the run checks numerically are also proved in Lean, in `RH.TensorPhysics` on OpenAI's own
`potential`/`tail`, standard axioms:
- `local_le_shifted`: the one-mode tag inequality;
- `saving_bounds`: the saving is the chemical potential times the Bose occupation.

## (1) How sharp the tag's slope is

| p | (p−1)/p² | K = 20p² | min v(λ_k)/k | at k | v/k at p² | every v ≥ k(p−1)/p² |
|---|---|---|---|---|---|---|
| 2 | 0.250000 | 80 | 0.265625 | 64 = 2⁶ | 0.500000 | yes |
| 3 | 0.222222 | 180 | 0.228395 | 81 = 3⁴ | 0.277778 | yes |
| 5 | 0.160000 | 500 | 0.162000 | 125 = 5³ | 0.170000 | yes |
| 7 | 0.122449 | 980 | 0.122935 | 343 = 7³ | 0.125850 | yes |
| 11 | 0.082645 | 2420 | 0.082720 | 1331 = 11³ | 0.083471 | yes |
| 13 | 0.071006 | 3380 | 0.071044 | 2197 = 13³ | 0.071499 | yes |

The slope `(p−1)/p²` is the sharp limit. `min v/k` falls toward it and stays above it, with each minimum at the largest
power of `p` within `K`.

Post hoc, not in the proposal: at every printed point `k = p^j` (`j ≥ 2`), the valuation is exactly
`v(λ_k) = k(p−1)/p² + 1/(p−1)`. This was checked at those points only.

## (2) One wire, one Dwork tag: the pressure with the chemical potential

Grid: `T = 1`; `a ∈ {0.1, 0.5, 1, 2}`; `λ ∈ {0.01, 0.1, 1}`; `p ∈ {2, 3, 5, 7, 1009, 10007}` (72 points). At every point
`L_p ≤ G(a + μ_p)`, with all 72 slacks positive.

The log's line "least slack 0.000e+00" is an artefact: the minimum was initialised at 0. The smallest printed slack is
`2.88e−10`, at `p = 10007`, `a = 2`, `λ = 0.01`.

**Effective chemical potential.** `μ_eff` is defined by `G(a + μ_eff) = L_p`, and `μ_eff/μ_p` is:
- **Band primes 1009 and 10007:** exactly `p²/(p−1)²` (`1.001985`, `1.000200`) at every `a` and `λ`. Every contributing
  degree is below `p`, so `v(λ_d) = d/(p−1)`, and the local pressure is exactly a geometric pressure at
  `μ = λ log p/(p−1)`.
- **Small primes:** at large `a`, where few quanta are occupied, the ratio is close to `p²/(p−1)²` and slightly above it:
  `4.037` against 4 (`p = 2`), `2.2585` against 2.25, `1.5640` against 1.5625, `1.361112` against 1.361111 (`p = 7`).
  The degrees `d ≥ p` that still contribute have valuation above `d/(p−1)`. It falls toward 1 as `a` drops and deep degrees `d ≥ p` fill (`p = 2`, `a = 0.1`, `λ = 0.01`: `1.93`;
  `p = 7`, `a = 0.1`: `1.43`).
- So the certified `μ_p = λ(p−1)/p² log p` is the deep-occupation limit of the tag's chemical potential.

**The saving.** The saving `G(a) − L_p` equals `μ_eff·n̄` to the printed digits at the band primes. For example, at
`p = 1009`, `a = 1`, `λ = 0.1` it is `3.9913e−4` against `3.9934e−4`, with `n̄ = 1/(e^{a/T} − 1)`, their `tail`. At small
`p` with `λ = 1` the shift is no longer small, and first order overshoots.

## (3) The chemical potentials at the band primes

In units of `λ` per quantum (per power of the output), at `q = 3`:

| X | m | A | μ at p ≈ X | p ≈ 2X | p ≈ 3X | total mS | energy (m+A) log 3 | net R | e^{1−R} |
|---|---|---|---|---|---|---|---|---|---|
| 10⁴ | 81 | 2 | 7.46e−2 | 4.01e−2 | 2.78e−2 | 88.32288 | 91.18482 | −2.86194 | 47.56 |
| 10⁵ | 243 | 2 | 2.80e−2 | 1.48e−2 | 1.02e−2 | 266.20430 | 269.16001 | −2.95571 | 52.23 |
| 10⁶ | 729 | 2 | 1.01e−2 | 5.29e−3 | 3.62e−3 | 800.84535 | 803.08558 | −2.24024 | 25.54 |
| 10⁷ | 2187 | 2 | 3.53e−3 | 1.84e−3 | 1.26e−3 | 2402.71421 | 2404.86230 | −2.14809 | 23.29 |
| 10⁸ | 6561 | 2 | 1.21e−3 | 6.27e−4 | 4.27e−4 | 7207.82149 | 7210.19245 | −2.37096 | 29.11 |

- **Each band prime carries a small chemical potential** `m(p−1)/p² log p`, about `m log X/X` at the bottom of the band.
  Over the band they add up to `mS ≈ m log 3`.
- **The net is negative at every X.** `R = mS − (m + A) log 3` is `−2.86 … −2.15`, exactly minus the `tensor_watch` ledger
  loss.
- **The Boltzmann bound `k/ℓ ≤ e^{1−R}` (`boltzmann_fraction`) is therefore vacuous** (23–52). At the true primes the tags
  never outweigh the archimedean energy, so nothing pushes the output's powers out. Under OpenAI's contradiction
  hypothesis `R ≥ m^ξ/2`, the bound would hold the output to a fraction `e^{1−R}` of the degree.
- **Dwork's small-degree potentials add almost nothing.** Their total `Σ m log p/(p−1)` exceeds `mS` by only
  `1.07e−2 … 8.7e−5`, about `m(4/3)/X`.

## Not computed

- A multi-tag local pressure: `n` tags from a product of `n` certified factors. The run used one Dwork factor; for
  `n > 1` only the certified shift `nμ_p` is known.
- The pressure of OpenAI's actual Bose systems (masks with several clauses, taps at several points).
- The `O(t^{−1} log t)` term of their theorem (the model has no exchange step).
