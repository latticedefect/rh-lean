# band_sweep — tables (generated from data/sweep_deg40.json, checked against data/sweep_deg80.json)

a = log(2.99)/2 = 0.5476366937; archKernel 0 = -5.3721834192; quadrature Gauss–Legendre degree 40 per unit interval (80 for the check); mpmath 40 digits.

Closed forms (M0_i, ĉ_i(7.3), G_ii) against direct quadrature, |difference|, i = 0, 1, 3: {'0': [2.2958874039497803e-41, 0.0, 0.0], '1': [0.0, 5.739718509874451e-42, 0.0], '3': [9.251144271512553e-45, 0.0, 0.0]}

| T | μ = farFloor | λ_min (J=10) | λ_min (J=45) | |Δλ_min| deg80−deg40 (J=45) | least feasible J | λ_min there | lam_need there | tol = margin/J |
|---|---|---|---|---|---|---|---|---|
| 18 | 0.0721 | -9.8813e-03 | -9.8813e-03 | 0.0e+00 | — | — | — | — |
| 20 | 0.1775 | -5.1732e-03 | -5.1732e-03 | 0.0e+00 | — | — | — | — |
| 22 | 0.2728 | -2.3580e-03 | -2.3580e-03 | 0.0e+00 | — | — | — | — |
| 25 | 0.4007 | -4.5692e-04 | -4.5692e-04 | 0.0e+00 | — | — | — | — |
| 30 | 0.5830 | -1.1525e-08 | -1.1525e-08 | 0.0e+00 | — | — | — | — |
| 35 | 0.7372 | 6.3335e-09 | 6.3332e-09 | 0.0e+00 | 32 | 6.3332e-09 | 3.7114e-10 | 1.863e-10 |
| 45 | 0.9885 | 2.6273e-08 | 2.4869e-08 | 0.0e+00 | 39 | 2.4869e-08 | 5.3422e-09 | 5.007e-10 |

Feasible = μ > 0, tailLoss < μ, λ_min > lam_need = crossConst²/(μ − tailLoss). λ_min is the smallest eigenvalue of G^{−1/2}MG^{−1/2} (basis-free: the hM pencil).
