# parity_gap — RESULTS

VERDICT: MIXED — no refuting outcome anywhere (186 runs: 31 x from 1.05 to 10, J = 20/30/40 per sector, dps 100/150):
the ground state is even and simple, even₀ < odd₀ < even₁ < odd₁ holds, and A₀'s ground state is even, simple and
one-signed in every run. But the registered convergence criterion (3 significant digits across J = 30 → 40 and
dps 100 → 150 for every tracked quantity) is met at **no** grid point, so by the registered rule nothing counts as
converged. Precision and quadrature are not the issue (dps 100 = dps 150 and N = 200 = N = 300 in all 30 stored digits);
basis truncation is: J = 30 → 40 changes even₀ by 0.04 % (x = 1.05), 3 % (3.5), 8 % (5), 24 % (6), ×11 (7), ×10⁴ (10).

## Per prediction
- **P1** (even, simple ground state; interlacing): holds in all 186 runs. Taking each ordering decision against the
  J = 30 → 40 change of its own two eigenvalues, every gap exceeds 10× that change for **x ≤ 5.01** (smallest ratio 11, at
  5.01); at x = 6 odd₀ − even₀ is only 5.4× the change; for x ≥ 6.99 the J-change exceeds the gaps (ordering undecided).
  The registered (stricter) reading — 3 digits on every quantity — decides nothing. P1: not refuted; not converged.
- **P2** (A₀ = form without pole): A₀'s ground state is even and simple by O(1) gaps (A₀ even₀ ≈ −1.3 … −5.1 against
  A₀ even₁, A₀ odd₀ ≥ 0) and one-signed (0 sign changes of `Σ cₙPₙ(u)` on 4001 points) at every x, J, dps. A₀ even₀ moves
  by rel. 2–10 × 10⁻⁴ from J = 30 to 40 (just short of the 5 × 10⁻⁴ criterion, met only at x = 1.05). Mechanism, read off
  the numbers: A₀ even₀ ≈ −2‖M‖²_{G⁻¹} (gain / 2‖M‖² between 0.919 and 0.994 on the grid: 0.965 at 1.05, 0.92 at 2, 0.963 at 3, 0.981 at 5, 0.994 at 10), i.e. on the even sector
  `A₀ = W − 2|M⟩⟨M|` with W ≥ 0 and nearly null on the low modes, so A₀'s ground state is essentially the Riesz vector of
  M, the positive function cosh(w/2) — Perron–Frobenius positivity holds, and for this reason.
- **P3** (margin vs rank-one shifts): margin = A₀ gap − gain − loss exactly. The gain cancels A₀'s parity gap to within
  the margin, and the odd loss removes 0.9989 (x = 3) … 0.99998 (x = 10) of A₀'s odd ground energy; margin / A₀ gap falls
  from 0.92 (x = 1.05) to 1.4 × 10⁻³⁵ (x = 10). odd₀/even₀ grows 1.70 → ≈ 2000 (non-monotone at 8.5, 9.5, where J is
  far from converged).

## Table (J = 40, dps 150; full 31-row tables in `data/tables.md`)

| x | even₀ | odd₀ | even₁ | odd₁ | odd₀/even₀ | A₀ even₀ | A₀ even₁ | A₀ odd₀ | gain | loss | A₀ g₀ sign ch. | rel ΔJ even₀ | ordering decided |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1.05 | 1.615 | 2.743 | 3.242 | 3.583 | 1.70 | 1.521 | 3.24 | 2.743 | 0.0941 | 4.08e−6 | 0 | 4.4e−4 | yes |
| 1.5 | 0.09064 | 0.6222 | 1.147 | 1.465 | 6.86 | −0.6817 | 1.121 | 0.6246 | 0.7723 | 2.35e−3 | 0 | 2.9e−3 | yes |
| 2 | 1.342e−3 | 0.07418 | 0.6615 | 0.9272 | 55.3 | −1.285 | 0.5833 | 0.08598 | 1.286 | 0.0118 | 0 | 6.7e−3 | yes |
| 2.5 | 1.055e−5 | 1.727e−3 | 0.07751 | 0.689 | 164 | −1.811 | 0.05382 | 0.02011 | 1.811 | 0.0184 | 0 | 0.021 | yes |
| 3 | 5.707e−8 | 1.559e−5 | 1.488e−3 | 0.08118 | 273 | −2.168 | 9.64e−4 | 0.01529 | 2.168 | 0.0153 | 0 | 0.023 | yes |
| 3.5 | 2.593e−10 | 9.696e−8 | 1.937e−5 | 2.239e−3 | 374 | −2.541 | 1.24e−5 | 8.37e−4 | 2.541 | 8.36e−4 | 0 | 0.034 | yes |
| 4 | 8.066e−13 | 5.125e−10 | 1.635e−7 | 3.142e−5 | 635 | −2.832 | 1.05e−7 | 1.17e−5 | 2.832 | 1.17e−5 | 0 | 0.049 | yes |
| 4.5 | 3.179e−15 | 2.989e−12 | 1.056e−9 | 2.252e−7 | 940 | −3.106 | 6.76e−10 | 8.30e−8 | 3.106 | 8.30e−8 | 0 | 0.076 | yes |
| 5 | 1.023e−17 | 1.089e−14 | 5.329e−12 | 1.912e−9 | 1065 | −3.331 | 3.41e−12 | 7.01e−10 | 3.331 | 7.01e−10 | 0 | 0.070 | yes |
| 6 | 8.55e−23 | 1.552e−19 | 1.50e−16 | 7.836e−14 | 1816 | −3.798 | 9.59e−17 | 2.87e−14 | 3.798 | 2.87e−14 | 0 | 0.24 | no (5.4×) |
| 7 | 8.367e−28 | 1.888e−24 | 2.087e−21 | 1.698e−18 | 2256 | −4.155 | 1.34e−21 | 6.21e−19 | 4.155 | 6.21e−19 | 0 | 11 | no |
| 8 | 1.314e−32 | 3.046e−29 | 4.199e−26 | 3.81e−23 | 2318 | −4.509 | 2.69e−26 | 1.40e−23 | 4.509 | 1.40e−23 | 0 | 120 | no |
| 9 | 1.07e−35 | 2.183e−32 | 2.525e−29 | 1.11e−26 | 2040 | −4.822 | 1.62e−29 | 4.09e−27 | 4.822 | 4.09e−27 | 0 | 9.4e3 | no |
| 10 | 3.378e−38 | 7.16e−35 | 8.319e−32 | 1.16e−29 | 2119 | −5.112 | 5.34e−32 | 4.29e−30 | 5.112 | 4.29e−30 | 0 | 1.1e4 | no |

Both sides of 2, 3, 4, 5, 7, 8, 9 (1.99/2.01, …, 8.99/9.01) are in `data/tables.md`: all continuous through the prime
power, all with the same orderings and signs.

## Reading (not registered)
- Why J does not converge: the brief's basis `(1 − u²)² Pₙ(u)` vanishes to second order at the window edges, while A₀'s
  ground state ≈ cosh(w/2) does not vanish there (the sign test's `Σ cₙPₙ = g/(1 − u²)²` peaks at u = ±1, 10⁵× its centre
  value). Rayleigh–Ritz then converges algebraically (≈ J^{−1.6} at x = 3.5). For comparison the plain even-Legendre basis
  of `2026-10-30_ground_state` gave even₀ = 2.487e−8 at x = 2.99, stable over J = 20/30/45, below this run's
  6.30e−8 at J = 40 (Rayleigh–Ritz: lower is better) — consistent with the edge factor being the obstruction.
- A's even ground state at x = 9.5, J = 40 (both dps) shows 2 sign changes of `Σ cₙPₙ` at u ≈ ±1 at relative size
  2.6e−14; all other runs 0. Read as an edge artefact of the unconverged basis; it was not a registered test.
- Option for a rerun (not done; needs Tom's yes): the same w-space code with the plain Legendre basis Pₙ(w/a) (no edge
  factor; autocorrelations are still exact polynomials), J = 30/40/60, same criterion.
