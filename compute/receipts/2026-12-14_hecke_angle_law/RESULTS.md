# hecke_angle_law — results (2026-12-14)

VERDICT: negative

The hypothesis (the one-link Wilson law at β*(q) matches the Hecke edge at every spin) is refuted: Wilson and Hecke agree
only at k = 1, where they are equal by construction. Every check of the Lean statements holds (no stop).

| quantity | value |
|---|---|
| mass of `μ_q`, q = 2, 3, 5, 7 (`plancherel_mass`) | 1 to 40 digits |
| `∫ χ_k dμ_q`, k = 0..8, against `q^{−k/2}` (even) and 0 (odd) (`plancherel_moment_pow`, `plancherel_moment`) | max error 5.6e−45 |
| `∫ a_{p^k} dμ_q` against 1 (even k), 0 (odd k) (`average_heckePow`) | max error 5.6e−45 |
| `∫ cos nθ dμ_q`, n = 1..8, against 0 (odd n), `−(q − 1)/(2q^{n/2})` (even n) (`plancherel_cos_odd`, `plancherel_cos_even`) | all within 1e−25 |
| cosh form of `μ_q` against its definition, 21 angles (`plancherel_eq_cosh`) | max 2.9e−41 |
| Hecke edge by Hecke's recursion against `(k + 1)/B_k(η)` (`edge_ratio`) | max 4.0e−41 |
| Wilson ratio by its integrals against `I_{k+1}(2β)/I₁(2β)` | max 2.3e−41 |
| k = 1: Wilson at β*(q) against the Hecke edge (`wilson_one_eq_edge`) | equal, max 2.3e−41 |
| (q, k ≥ 2) with \|Wilson − Hecke\| > 1e−9 | 20 of 20 |

The three ratios at spin k/2: (a) Wilson `decayRatio k β*(q)`, (b) Hecke edge `(k + 1)/B_k(η)`, (c) Plancherel
`e^{−kη}/(k + 1)` (even k), 0 (odd k). β*(2) = 12.98257, β*(3) = 5.45638, β*(5) = 2.78014, β*(7) = 2.02329.

| q | k | (a) Wilson | (b) Hecke edge | (a)/(b) − 1 | (c) Plancherel |
|---|---|---|---|---|---|
| 2 | 1 | 0.942809 | 0.942809 | 0 | 0 |
| 2 | 2 | 0.854758 | 0.857143 | −0.28 % | 0.166667 |
| 2 | 3 | 0.745292 | 0.754247 | −1.19 % | 0 |
| 2 | 4 | 0.625129 | 0.645161 | −3.10 % | 0.05 |
| 2 | 5 | 0.504535 | 0.538748 | −6.35 % | 0 |
| 2 | 6 | 0.391954 | 0.440945 | −11.1 % | 0.017857 |
| 3 | 2 | 0.682564 | 0.692308 | −1.41 % | 0.111111 |
| 3 | 4 | 0.322808 | 0.371901 | −13.2 % | 0.022222 |
| 3 | 6 | 0.108454 | 0.172919 | −37.3 % | 0.005291 |
| 5 | 2 | 0.463799 | 0.483871 | −4.15 % | 0.066667 |
| 5 | 6 | 0.015665 | 0.044801 | −65.0 % | 0.001143 |
| 7 | 2 | 0.346177 | 0.368421 | −6.04 % | 0.047619 |
| 7 | 6 | 0.004451 | 0.017493 | −74.6 % | 0.000416 |

(All 24 rows are in log.txt.) The earlier reader's q = 2 pairs: (0.855, 0.857) is k = 2 and checks (0.854758 against
0.857143). (0.392, 0.441) is not k = 3; it is k = 6, spin 3 (0.391954 against 0.440945). At k = 3 the pair is
0.745292 against 0.754247.

As q → 1 the gap is fourth order in the rapidity: (Wilson − Hecke)/η⁴ at q = 1.01 is −0.2222, −0.9999, −2.7996,
−6.2209, −11.9965 for k = 2..6. Post hoc (not in the proposal): these tend to `−k(k + 2)(k − 1)(k + 3)/180`
(−2/9, −1, −14/5, −56/9, −12), matched to 7 digits or more at q = 1.0001; a fit, not derived.

Read: the bridge `r1(β*(q)) = sech η` fixes one number, the spin-½ ratio. Beyond it the one-link Wilson law decays faster
than the Hecke edge at every q and k tested (Wilson below Hecke, the relative shortfall growing with k and q). Both expand as
`1 − k(k + 2)η²/6`, which is why they are close at q = 2, k = 2 (0.28 %); they split at η⁴. The Plancherel average (c) is
a third, different law: zero at odd spin, `e^{−kη}/(k + 1)` at even spin, below both. So the Hecke angle law is not the
Wilson law at any coupling (`plancherel_ne_wilson`), and the Wilson law at β*(q) is not the Hecke edge beyond spin ½.
