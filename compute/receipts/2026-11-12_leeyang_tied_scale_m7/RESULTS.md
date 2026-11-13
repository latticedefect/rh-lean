# leeyang_tied_scale_m7 — results (2026-11-12)

VERDICT: positive

| quantity | value |
|---|---|
| solver control residual (10 sites) | 0.00e+00 |
| M = 1: solved at some sigma / all fail / best E_zeros | True / False / 7.249e-01 |
| M = 2: solved at some sigma / all fail / best E_zeros | True / False / 6.597e-01 |
| M = 3: solved at some sigma / all fail / best E_zeros | True / False / 6.000e-01 |
| M = 4: solved at some sigma / all fail / best E_zeros | True / False / 5.672e-01 |
| M = 5: solved at some sigma / all fail / best E_zeros | True / False / 5.190e-01 |
| M = 6: solved at some sigma / all fail / best E_zeros | True / False / 5.018e-01 |
| M = 7: solved at some sigma / all fail / best E_zeros | True / False / 4.719e-01 |
| H1 (all M solved) | True |
| H2 (E(7) < E(3)) | True |
| R1 | False |
| C-J (exact Jacobian vs central differences) | 1.81e-10 |
| C-R (old rows M <= 6 reproduced, max relative difference) | 0.00e+00 |

| M | f | sigma | min a_k | max a_k/C(2M,k) | necessary | residual | angle err | J_min>0 | #J=0 | J_max | E_zeros | E_J | best start nfev | scale wall (s) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 0.25 | 0.1981 | 1.00e+00 | 1.000 | True | 0.00e+00 | 0.00e+00 | 2.97e-02 | 0 | 0.030 | 7.25e-01 | 7.25e-01 | 10 | 0.0 |
| 1 | 0.5 | 0.1787 | 1.00e+00 | 1.000 | True | 0.00e+00 | 0.00e+00 | 1.01e-01 | 0 | 0.101 | 7.53e-01 | 7.53e-01 | 8 | 0.0 |
| 1 | 0.75 | 0.1628 | 1.00e+00 | 1.000 | True | 0.00e+00 | 0.00e+00 | 2.03e-01 | 0 | 0.203 | 7.71e-01 | 7.71e-01 | 8 | 0.0 |
| 2 | 0.25 | 0.1427 | 1.00e+00 | 1.000 | True | 0.00e+00 | 2.66e-15 | 6.79e-06 | 0 | 0.229 | 6.60e-01 | 6.60e-01 | 59 | 0.0 |
| 2 | 0.5 | 0.1365 | 1.00e+00 | 1.000 | True | 0.00e+00 | 8.88e-16 | 2.89e-09 | 0 | 0.403 | 6.77e-01 | 6.77e-01 | 55 | 0.0 |
| 2 | 0.75 | 0.1308 | 1.00e+00 | 1.000 | True | 0.00e+00 | 4.44e-16 | 5.82e-03 | 0 | 0.142 | 6.91e-01 | 6.91e-01 | 42 | 0.0 |
| 3 | 0.25 | 0.1192 | 1.00e+00 | 1.000 | True | 0.00e+00 | 1.60e-14 | 2.67e-03 | 0 | 0.174 | 6.00e-01 | 6.00e-01 | 47 | 0.0 |
| 3 | 0.5 | 0.1133 | 1.00e+00 | 1.000 | True | 2.22e-16 | 1.33e-15 | 8.80e-07 | 0 | 0.208 | 6.23e-01 | 6.23e-01 | 65 | 0.1 |
| 3 | 0.75 | 0.1081 | 1.00e+00 | 1.000 | True | 0.00e+00 | 4.88e-15 | 8.68e-07 | 0 | 0.238 | 6.42e-01 | 6.42e-01 | 62 | 0.0 |
| 4 | 0.25 | 0.1012 | 1.00e+00 | 1.000 | True | 4.44e-16 | 1.86e-13 | 8.87e-10 | 0 | 0.272 | 5.67e-01 | 5.67e-01 | 152 | 0.2 |
| 4 | 0.5 | 0.0992 | 1.00e+00 | 1.000 | True | 0.00e+00 | 8.22e-14 | 1.66e-09 | 0 | 0.269 | 5.77e-01 | 5.77e-01 | 119 | 0.1 |
| 4 | 0.75 | 0.0972 | 1.00e+00 | 1.000 | True | 2.22e-16 | 5.77e-15 | 1.11e-04 | 0 | 0.249 | 5.87e-01 | 5.87e-01 | 117 | 0.1 |
| 5 | 0.25 | 0.0921 | 1.00e+00 | 1.000 | True | 4.44e-16 | 2.05e-13 | 1.90e-05 | 0 | 0.194 | 5.19e-01 | 5.19e-01 | 150 | 0.8 |
| 5 | 0.5 | 0.0891 | 1.00e+00 | 1.000 | True | 4.44e-16 | 6.31e-14 | 4.20e-09 | 0 | 0.218 | 5.38e-01 | 5.38e-01 | 463 | 0.7 |
| 5 | 0.75 | 0.0863 | 1.00e+00 | 1.000 | True | 4.44e-16 | 1.09e-13 | 3.02e-06 | 0 | 0.348 | 5.54e-01 | 5.54e-01 | 380 | 0.6 |
| 6 | 0.25 | 0.0818 | 1.00e+00 | 1.000 | True | 8.88e-16 | 3.16e-13 | 3.07e-06 | 0 | 0.220 | 5.02e-01 | 5.02e-01 | 367 | 10.0 |
| 6 | 0.5 | 0.0800 | 1.00e+00 | 1.000 | True | 8.88e-16 | 9.01e-13 | 1.10e-07 | 0 | 0.298 | 5.14e-01 | 5.14e-01 | 523 | 4.5 |
| 6 | 0.75 | 0.0784 | 1.00e+00 | 1.000 | True | 8.88e-16 | 1.99e-13 | 2.98e-13 | 0 | 0.288 | 5.25e-01 | 5.25e-01 | 315 | 3.9 |
| 7 | 0.25 | 0.0757 | 1.00e+00 | 1.000 | True | 5.11e-10 | 2.28e-05 | 1.60e-12 | 0 | 0.293 | 4.72e-01 | 4.72e-01 | 3016 | 146.7 |
| 7 | 0.5 | 0.0746 | 1.00e+00 | 1.000 | True | 8.88e-16 | 6.76e-12 | 1.53e-08 | 0 | 0.296 | 4.81e-01 | 4.81e-01 | 2205 | 70.4 |
| 7 | 0.75 | 0.0735 | 1.00e+00 | 1.000 | True | 8.88e-16 | 3.54e-12 | 7.68e-14 | 0 | 0.256 | 4.89e-01 | 4.89e-01 | 2120 | 54.1 |

## Run B: M = 8 (reported, no verdict; finished inside its one-hour budget)

| M | f | sigma | min a_k | max a_k/C(2M,k) | necessary | residual | angle err | J_min>0 | #J=0 | J_max | E_zeros | E_J | best start nfev | scale wall (s) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 8 | 0.25 | 0.0706 | 1.00e+00 | 1.000 | True | 1.54e-09 | 2.07e-04 | 3.08e-12 | 0 | 0.657 | 4.46e-01 | 4.46e-01 | 3409 | 464.5 |
| 8 | 0.5 | 0.0688 | 1.00e+00 | 1.000 | True | 1.78e-15 | 1.65e-11 | 2.09e-07 | 0 | 0.269 | 4.62e-01 | 4.62e-01 | 4249 | 630.3 |
| 8 | 0.75 | 0.0671 | 1.00e+00 | 1.000 | True | 1.78e-15 | 5.73e-12 | 2.20e-11 | 0 | 0.352 | 4.76e-01 | 4.76e-01 | 3017 | 428.4 |

## Summary (written by hand after both runs; the verdict line is run A's, by the old proposal's rule)
- **Positive.** Every `M ≤ 7` is solved at all three registered scales (H1); `E(7) = 0.472 < E(3) = 0.600` (H2); R1 holds nowhere; the
  solver control passed (0), C-J 1.8·10⁻¹⁰, C-R exact (the old `σ`, necessary conditions and `E_zeros` at `M ≤ 6` reproduced to 0,
  every old solved row solved again; the fitted `J` differ from the old ones, a different local solution, as expected with another
  Jacobian).
- `M = 7` (14 sites, 91 couplings): residual 8.9·10⁻¹⁶ at `f = ½, ¾` (root angles to 7·10⁻¹²), but only 5.1·10⁻¹⁰ at `f = ¼` (solved by
  the registered `10⁻⁸`; angles to 2.3·10⁻⁵; none of the 12 starts reached round-off there, the next best 7.9·10⁻⁸). Smallest positive
  coupling 1.6·10⁻¹², 1.5·10⁻⁸, 7.7·10⁻¹⁴; none exactly 0; largest 0.26–0.30. `E` 0.472, 0.481, 0.489.
- `M = 8` (16 sites, 120 couplings): the same pattern: round-off at `f = ½, ¾` (1.8·10⁻¹⁵; angles to 1.6·10⁻¹¹), 1.5·10⁻⁹ at `f = ¼`
  (angles to 2.1·10⁻⁴; no start below 1.2·10⁻⁸ otherwise). Smallest positive coupling 3·10⁻¹², 2·10⁻⁷, 2·10⁻¹¹; largest 0.27–0.66.
  `E` 0.446, 0.462, 0.476. The best `E` per `M` keeps falling slowly: 0.725, 0.660, 0.600, 0.567, 0.519, 0.502, 0.472, 0.446 (`M = 1 … 8`).
- Reading: up to eight zero pairs the tied-scale polynomials are ferromagnets, so on this evidence nothing separates
  `XiIsLeeYangLimit` from RH along this construction (it uses the zeros; it is not a route to proving RH). The scale `f = ¼` (the `M`-th
  root angle `σγ_M` closest to `π`) is where the fit first stops reaching round-off at `M = 7, 8`, and the smallest couplings stay near
  10⁻¹², the things to watch at larger `M`.
