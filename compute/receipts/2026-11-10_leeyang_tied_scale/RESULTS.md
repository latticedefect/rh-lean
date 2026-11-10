# leeyang_tied_scale — results (2026-11-10)

VERDICT: inconclusive

By the registered rule: H and R2 need `M = 7`, which the run did not reach (stopped); R1 holds for no `M ≤ 6`. The solver control
passed (residual 0.00e+00).

## What was measured (`M = 1 … 6`, every registered scale)
- Every `P_{M,σ}(z) = ∏_{j ≤ M} (z² − 2cos(σγ_j) z + 1)` passes the necessary conditions and **is the diagonal partition function of a
  ferromagnet on 2M sites, to round-off**: log-coefficient residual ≤ 8.9e−16, realised root angles within 1.3e−12 of `σγ_j`, all `J ≥ 0`.
- The smallest positive coupling falls toward zero (3e−2 at `M = 1`, ~1e−14 at `M = 5, 6`); one or two couplings are exactly 0 in some
  fits; the largest stays 0.15–0.36.
- The relative sup error to `Ξ/Ξ(0)` on `|t| ≤ 10` falls slowly with `M`: best per `M` 0.725, 0.660, 0.600, 0.567, 0.519, 0.502 (`M = 1 … 6`);
  the fitted ferromagnet's own approximant has the same error (its roots are the targets).

| M | f | σ | necessary | residual | angle err | J_min > 0 | #J = 0 | J_max | E_zeros | E_J |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 0.25 | 0.1981 | True | 0.0e+00 | 0.0e+00 | 3.0e-02 | 0 | 0.030 | 0.725 | 0.725 |
| 1 | 0.5 | 0.1787 | True | 0.0e+00 | 0.0e+00 | 1.0e-01 | 0 | 0.101 | 0.753 | 0.753 |
| 1 | 0.75 | 0.1628 | True | 0.0e+00 | 0.0e+00 | 2.0e-01 | 0 | 0.203 | 0.771 | 0.771 |
| 2 | 0.25 | 0.1427 | True | 0.0e+00 | 2.7e-15 | 4.7e-05 | 0 | 0.150 | 0.660 | 0.660 |
| 2 | 0.5 | 0.1365 | True | 0.0e+00 | 8.9e-16 | 7.1e-09 | 0 | 0.192 | 0.677 | 0.677 |
| 2 | 0.75 | 0.1308 | True | 2.2e-16 | 6.7e-16 | 2.1e-03 | 0 | 0.178 | 0.691 | 0.691 |
| 3 | 0.25 | 0.1192 | True | 0.0e+00 | 2.8e-14 | 1.5e-03 | 1 | 0.181 | 0.600 | 0.600 |
| 3 | 0.5 | 0.1133 | True | 0.0e+00 | 2.2e-15 | 2.2e-10 | 0 | 0.150 | 0.623 | 0.623 |
| 3 | 0.75 | 0.1081 | True | 0.0e+00 | 2.2e-15 | 3.1e-06 | 0 | 0.219 | 0.642 | 0.642 |
| 4 | 0.25 | 0.1012 | True | 4.4e-16 | 9.6e-14 | 2.2e-08 | 0 | 0.305 | 0.567 | 0.567 |
| 4 | 0.5 | 0.0992 | True | 2.2e-16 | 4.4e-14 | 1.4e-07 | 0 | 0.239 | 0.577 | 0.577 |
| 4 | 0.75 | 0.0972 | True | 0.0e+00 | 9.3e-15 | 1.2e-08 | 0 | 0.165 | 0.587 | 0.587 |
| 5 | 0.25 | 0.0921 | True | 4.4e-16 | 6.6e-13 | 2.2e-08 | 0 | 0.356 | 0.519 | 0.519 |
| 5 | 0.5 | 0.0891 | True | 4.4e-16 | 2.2e-13 | 1.5e-11 | 0 | 0.265 | 0.538 | 0.538 |
| 5 | 0.75 | 0.0863 | True | 4.4e-16 | 9.3e-15 | 1.7e-14 | 0 | 0.315 | 0.554 | 0.554 |
| 6 | 0.25 | 0.0818 | True | 4.4e-16 | 1.3e-12 | 1.5e-14 | 0 | 0.324 | 0.502 | 0.502 |
| 6 | 0.5 | 0.0800 | True | 8.9e-16 | 5.3e-13 | 3.0e-12 | 1 | 0.290 | 0.514 | 0.514 |
| 6 | 0.75 | 0.0784 | True | 8.9e-16 | 2.7e-13 | 6.0e-11 | 0 | 0.331 | 0.525 | 0.525 |

## Reading
Up to six zero pairs, the tied-scale inverse Lee–Yang problem has exact ferromagnetic solutions, so nothing here separates
`XiIsLeeYangLimit` from RH: on this evidence it is RH-equivalent along this construction, not stronger. The error's slow fall is the
tail of zeros above `π/σ` on the disc (radius 10 against `γ_1 = 14.13`), as the proposal's derivation expects. This uses the zeros, so it
is not a route to proving RH. The collapsing smallest coupling is the thing to watch at larger `M`.
