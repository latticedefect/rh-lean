# sampled_polya — results (2026-11-12)

VERDICT: R negative; F positive

Controls: C1 1.1e-54, C2_rel 1.3e-117, C2_at_gamma1 1.2e-120, C3_disagreements 0, C4_disagreements 0, C5_solver 0.0e+00, C5_jac_rel 1.8e-10 (PASS)

HR False, RR True (points [(1.5, 192), (1.5, 256), (1.75, 192), (1.75, 256)]); HF True, RF False (on-circle points with N ≤ 14: 6).

## Roots on the circle: n_c/N (✓ = all on the circle); `nec` = the necessary conditions a_k ≤ C(N, k)

| L \ N | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 24 | 32 | 48 | 64 | 96 | 128 | 192 | 256 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 0.25 | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| 0.5 | 0/4 ¬nec | 2/6 | 4/8 | 6/10 | 8/12 | 10/14 | 12/16 | 20/24 | 28/32 | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| 0.75 | 0/4 ¬nec | 0/6 ¬nec | 2/8 ¬nec | 2/10 ¬nec | 4/12 ¬nec | 6/14 | 8/16 | 20/24 | 28/32 | 44/48 | 60/64 | 92/96 | 124/128 | 188/192 | 252/256 |
| 1.0 | 0/4 ¬nec | 0/6 ¬nec | 0/8 ¬nec | 2/10 ¬nec | 2/12 ¬nec | 4/14 ¬nec | 6/16 ¬nec | 12/24 ¬nec | 20/32 | 36/48 | 52/64 | 84/96 | 116/128 | 180/192 | 244/256 |
| 1.25 | 0/4 ¬nec | 0/6 ¬nec | 0/8 ¬nec | 0/10 ¬nec | 2/12 ¬nec | 2/14 ¬nec | 2/16 ¬nec | 6/24 ¬nec | 12/32 ¬nec | 28/48 ¬nec | 44/64 | 76/96 | 108/128 | 172/192 | 236/256 |
| 1.5 | 0/4 ¬nec | 0/6 ¬nec | 0/8 ¬nec | 0/10 ¬nec | 0/12 ¬nec | 2/14 ¬nec | 2/16 ¬nec | 6/24 ¬nec | 10/32 ¬nec | 20/48 ¬nec | 30/64 ¬nec | 60/96 | 92/128 | 156/192 | 220/256 |
| 1.75 | 0/4 ¬nec | 0/6 ¬nec | 0/8 ¬nec | 0/10 ¬nec | 0/12 ¬nec | 0/14 ¬nec | 2/16 ¬nec | 4/24 ¬nec | 6/32 ¬nec | 14/48 ¬nec | 24/64 ¬nec | 46/96 ¬nec | 72/128 ¬nec | 132/192 | 196/256 |
| 2.0 | 0/4 ¬nec | 0/6 ¬nec | 0/8 ¬nec | 0/10 ¬nec | 0/12 ¬nec | 0/14 ¬nec | 0/16 ¬nec | 2/24 ¬nec | 6/32 ¬nec | 12/48 ¬nec | 20/64 ¬nec | 36/96 ¬nec | 58/128 ¬nec | 106/192 ¬nec | 158/256 ¬nec |

## E (relative sup error of W against Ξ/Ξ(0) on |t| ≤ 10)

| L \ N | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 24 | 32 | 48 | 64 | 96 | 128 | 192 | 256 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 0.25 | 0.67 | 0.7 | 0.71 | 0.72 | 0.72 | 0.73 | 0.73 | 0.74 | 0.74 | 0.74 | 0.74 | 0.75 | 0.75 | 0.75 | 0.75 |
| 0.5 | 0.082 | 0.15 | 0.19 | 0.21 | 0.23 | 0.24 | 0.25 | 0.27 | 0.28 | 0.29 | 0.29 | 0.3 | 0.3 | 0.3 | 0.3 |
| 0.75 | 0.061 | 0.0015 | 0.0016 | 0.0033 | 0.0049 | 0.0064 | 0.0076 | 0.011 | 0.013 | 0.015 | 0.016 | 0.017 | 0.018 | 0.019 | 0.019 |
| 1.0 | 0.22 | 0.027 | 0.0015 | 4.6e-05 | 1.1e-06 | 7.5e-07 | 1.5e-06 | 6e-06 | 1.1e-05 | 1.8e-05 | 2.2e-05 | 2.8e-05 | 3.1e-05 | 3.4e-05 | 3.6e-05 |
| 1.25 | 0.37 | 0.11 | 0.016 | 0.0015 | 9.5e-05 | 5.2e-06 | 2.5e-07 | 1.2e-12 | 5.9e-12 | 2.7e-11 | 5.1e-11 | 9.2e-11 | 1.2e-10 | 1.5e-10 | 1.7e-10 |
| 1.5 | 0.7 | 0.22 | 0.061 | 0.011 | 0.0015 | 0.00015 | 1.4e-05 | 4.1e-10 | 5.2e-15 | 2e-32 | 2e-32 | 2e-32 | 2e-32 | 2e-32 | 2e-32 |
| 1.75 | 0.86 | 0.32 | 0.14 | 0.039 | 0.0084 | 0.0015 | 0.00021 | 4.1e-08 | 3.5e-12 | 2.1e-16 | 2e-32 | 2.1e-16 | 2e-32 | 2.1e-16 | 2e-32 |
| 2.0 | 0.88 | 0.46 | 0.22 | 0.087 | 0.027 | 0.0069 | 0.0015 | 1.1e-06 | 4.1e-10 | 2e-16 | 2e-32 | 2.1e-16 | 2e-32 | 2.1e-16 | 2e-32 |

## Zero error (max over γ₁ … γ₅ below π/σ of the distance to the nearest real zero of W; — if none compared)

| L \ N | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 24 | 32 | 48 | 64 | 96 | 128 | 192 | 256 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 0.25 | 4.5 | 2.8 | 3.5 | 4.3 | 4.9 | 5.3 | 5.6 | 5.5 | 5.2 | 5 | 4.8 | 4.9 | 5 | 5.1 | 5.2 |
| 0.5 | — | 1.5 | 3 | 3.7 | 4.2 | 4.5 | 4.7 | 5.1 | 5.3 | 1.4 | 1.3 | 1.4 | 1.5 | 1.6 | 1.6 |
| 0.75 | — | — | 0.057 | 0.0027 | 3.4 | 2.1 | 2.9 | 1.6 | 1.2 | 0.91 | 1 | 1.1 | 1.2 | 1.2 | 1.3 |
| 1.0 | — | — | — | 0.25 | 0.0026 | 0.23 | 0.33 | 0.086 | 0.39 | 1 | 1.4 | 1.8 | 2 | 1.9 | 1.8 |
| 1.25 | — | — | — | — | 0.4 | 0.00036 | 0.00048 | 0.0012 | 1.4e-05 | 5.7e-08 | 2.2e-08 | 1.4e-07 | 2.9e-07 | 5.1e-07 | 6.4e-07 |
| 1.5 | — | — | — | — | — | 0.45 | 0.056 | 0.33 | 0.45 | 3.4e-12 | 1.8e-15 | 1.8e-15 | 1.8e-15 | 1.8e-15 | 1.8e-15 |
| 1.75 | — | — | — | — | — | — | 0.4 | 0.33 | 0.002 | 1.3e-07 | 1.8e-15 | 1.8e-15 | 1.8e-15 | 1.8e-15 | 1.8e-15 |
| 2.0 | — | — | — | — | — | — | — | 0.0026 | 0.33 | 0.00067 | 3.4e-12 | 1.8e-15 | 1.8e-15 | 1.8e-15 | 1.8e-15 |

## Off-circle roots found by polyroots (N ≤ 64): count, largest |log|z||, their angles

| L | N | n on (polyroots) | n_c (sign changes) | off | max |log|z|| | angles of off roots (rad) | how |
|---|---|---|---|---|---|---|---|
| 0.5 | 4 | 0 | 0 | 4 | 1.74 | 3.142, 3.142 | polyroots |
| 0.5 | 6 | 2 | 2 | 4 | 0.466 | 2.358, 2.358 | polyroots |
| 0.5 | 8 | 4 | 4 | 4 | 0.252 | 1.707, 1.707 | polyroots |
| 0.5 | 10 | 6 | 6 | 4 | 0.168 | 1.350, 1.350 | polyroots |
| 0.5 | 12 | 8 | 8 | 4 | 0.121 | 1.120, 1.120 | polyroots |
| 0.5 | 14 | 10 | 10 | 4 | 0.092 | 0.957, 0.957 | polyroots |
| 0.5 | 16 | 12 | 12 | 4 | 0.072 | 0.837, 0.837 | polyroots |
| 0.5 | 24 | 20 | 20 | 4 | 0.0321 | 0.557, 0.557 | polyroots |
| 0.5 | 32 | 28 | 28 | 4 | 0.0154 | 0.417, 0.417 | polyroots |
| 0.75 | 4 | 0 | 0 | 4 | 5.58 | 3.142, 3.142 | polyroots |
| 0.75 | 6 | 0 | 0 | 6 | 4.21 | 3.142, 3.142, 3.142 | polyroots |
| 0.75 | 8 | 2 | 2 | 6 | 3.13 | 3.142, 3.142, 3.142 | polyroots |
| 0.75 | 10 | 2 | 2 | 8 | 1.91 | 3.142, 3.142, 2.881, 2.881 | polyroots |
| 0.75 | 12 | 4 | 4 | 8 | 1.47 | 2.829, 2.829, 2.332, 2.332 | polyroots |
| 0.75 | 14 | 6 | 6 | 8 | 1.18 | 2.327, 2.327, 1.987, 1.987 | polyroots |
| 0.75 | 16 | 8 | 8 | 8 | 0.99 | 2.002, 2.002, 1.730, 1.730 | polyroots |
| 0.75 | 24 | 20 | 20 | 4 | 0.598 | 1.139, 1.139 | polyroots |
| 0.75 | 32 | 28 | 28 | 4 | 0.428 | 0.849, 0.849 | polyroots |
| 0.75 | 48 | 44 | 44 | 4 | 0.273 | 0.561, 0.561 | polyroots |
| 0.75 | 64 | 60 | 60 | 4 | 0.2 | 0.419, 0.419 | polyroots |
| 1.0 | 4 | 0 | 0 | 4 | 12.3 | 3.142, 3.142 | polyroots |
| 1.0 | 6 | 0 | 0 | 6 | 9.72 | 3.142, 3.142, 3.142 | polyroots |
| 1.0 | 8 | 0 | 0 | 8 | 7.94 | 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.0 | 10 | 2 | 2 | 8 | 6.63 | 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.0 | 12 | 2 | 2 | 10 | 5.61 | 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.0 | 14 | 4 | 4 | 10 | 4.74 | 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.0 | 16 | 6 | 6 | 10 | 3.91 | 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.0 | 24 | 12 | 12 | 12 | 2.2 | 2.815, 2.815, 2.512, 2.512, 2.025, 2.025 | polyroots |
| 1.0 | 32 | 20 | 20 | 12 | 1.57 | 2.075, 2.075, 1.862, 1.862, 1.512, 1.512 | polyroots |
| 1.0 | 48 | 36 | 36 | 12 | 1 | 1.359, 1.359, 1.228, 1.228, 1.001, 1.001 | polyroots |
| 1.0 | 64 | 52 | 52 | 12 | 0.738 | 1.010, 1.010, 0.915, 0.915, 0.748, 0.748 | polyroots |
| 1.25 | 4 | 0 | 0 | 4 | 24.4 | 3.142, 3.142 | polyroots |
| 1.25 | 6 | 0 | 0 | 6 | 19.7 | 3.142, 3.142, 3.142 | polyroots |
| 1.25 | 8 | 0 | 0 | 8 | 16.3 | 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.25 | 10 | 0 | 0 | 10 | 13.9 | 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.25 | 12 | 2 | 2 | 10 | 12.1 | 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.25 | 14 | 2 | 2 | 12 | 10.6 | 3.142, 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.25 | 16 | 2 | 2 | 14 | 9.48 | 3.142, 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.25 | 24 | 6 | 6 | 18 | 6.3 | 3.142, 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.25 | 32 | 12 | 12 | 20 | 4.22 | 3.142, 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.25 | 48 | 28 | 28 | 20 | 2.67 | 2.748, 2.748, 2.587, 2.587, 2.376, 2.376 | polyroots |
| 1.25 | 64 | 44 | 44 | 20 | 1.96 | 2.039, 2.039, 1.922, 1.922, 1.769, 1.769 | polyroots |
| 1.5 | 4 | 0 | 0 | 4 | 45.6 | 3.142, 3.142 | polyroots |
| 1.5 | 6 | 0 | 0 | 6 | 37.6 | 3.142, 3.142, 3.142 | polyroots |
| 1.5 | 8 | 0 | 0 | 8 | 31.6 | 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.5 | 10 | 0 | 0 | 10 | 27.1 | 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.5 | 12 | 0 | 0 | 12 | 23.7 | 3.142, 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.5 | 14 | 2 | 2 | 12 | 21 | 3.142, 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.5 | 16 | 2 | 2 | 14 | 18.9 | 3.142, 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.5 | 24 | 6 | 6 | 18 | 13.3 | 3.142, 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.5 | 32 | 10 | 10 | 22 | 10.2 | 3.142, 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.5 | 48 | 20 | 20 | 28 | 6.2 | 3.142, 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.5 | 64 | 30 | 30 | 34 | 4.53 | 3.142, 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.75 | 4 | 0 | 0 | 4 | 81.9 | 3.142, 3.142 | polyroots |
| 1.75 | 6 | 0 | 0 | 6 | 69 | 3.142, 3.142, 3.142 | polyroots |
| 1.75 | 8 | 0 | 0 | 8 | 58.7 | 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.75 | 10 | 0 | 0 | 10 | 50.8 | 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.75 | 12 | 0 | 0 | 12 | 44.7 | 3.142, 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.75 | 14 | 0 | 0 | 14 | 39.8 | 3.142, 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.75 | 16 | 2 | 2 | 14 | 35.9 | 3.142, 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.75 | 24 | 4 | 4 | 20 | 25.7 | 3.142, 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.75 | 32 | 6 | 6 | 26 | 19.9 | 3.142, 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.75 | 48 | 14 | 14 | 34 | 13.6 | 3.142, 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 1.75 | 64 | 24 | 24 | 40 | 9.64 | 3.142, 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 2.0 | 4 | 0 | 0 | 4 | 144 | 3.142, 3.142 | polyroots |
| 2.0 | 6 | 0 | 0 | 6 | 123 | 3.142, 3.142, 3.142 | polyroots |
| 2.0 | 8 | 0 | 0 | 8 | 106 | 3.142, 3.142, 3.142, 3.142 | polyroots |
| 2.0 | 10 | 0 | 0 | 10 | 92.6 | 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 2.0 | 12 | 0 | 0 | 12 | 82 | 3.142, 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 2.0 | 14 | 0 | 0 | 14 | 73.4 | 3.142, 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 2.0 | 16 | 0 | 0 | 16 | 66.4 | 3.142, 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 2.0 | 24 | 2 | 2 | 22 | 47.9 | 3.142, 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 2.0 | 32 | 6 | 6 | 26 | 37.4 | 3.142, 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 2.0 | 48 | 12 | 12 | 36 | 25.9 | 3.142, 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |
| 2.0 | 64 | 20 | 20 | 44 | 19.8 | 3.142, 3.142, 3.142, 3.142, 3.142, 3.142 | polyroots |

## The inverse fit (on-circle Q with N ≤ 14)

| L | N | σ | residual | solved | angle err | J_min > 0 | #J = 0 | J_max | E |
|---|---|---|---|---|---|---|---|---|---|
| 0.25 | 4 | 0.1250 | 0.00e+00 | True | 0.00e+00 | 4.60e-04 | 0 | 0.355 | 0.67 |
| 0.25 | 6 | 0.0833 | 1.67e-16 | True | 4.44e-16 | 7.48e-04 | 0 | 0.476 | 0.697 |
| 0.25 | 8 | 0.0625 | 1.67e-16 | True | 6.66e-16 | 6.70e-04 | 0 | 0.772 | 0.71 |
| 0.25 | 10 | 0.0500 | 3.33e-16 | True | 8.88e-16 | 6.17e-06 | 0 | 1.005 | 0.718 |
| 0.25 | 12 | 0.0417 | 5.55e-16 | True | 1.55e-15 | 2.50e-05 | 0 | 1.048 | 0.723 |
| 0.25 | 14 | 0.0357 | 4.44e-16 | True | 4.44e-16 | 1.92e-05 | 0 | 45.896 | 0.727 |

## Summary (written by hand after the run, from the tables above and `data/roots.jsonl`; the verdict line is the analyze stage's)
Every control passed (C1 1.1·10⁻⁵⁴; C2: `2σT(σt)` equals `Ξ(t)` to 1.3·10⁻¹¹⁷ and vanishes at `γ₁` to 1.2·10⁻¹²⁰, so the samples carry
the sealed normalisation `∫Φ cos(zu) du = ½Ξ(z)`; C3, C4 no disagreement; C5 solver 0, Jacobian 1.8·10⁻¹⁰).
- **R negative: where the sampled kernel approximates `Ξ`, it is not Lee–Yang.** At `L = 1.5` the polynomial has 156 of 192 and 220 of
  256 roots on the circle, at `L = 1.75` 132 of 192 and 196 of 256, although there `E ≤ 2·10⁻¹⁶` (the approximant equals `Ξ/Ξ(0)` on
  `|t| ≤ 10` to working precision) and its first five zeros are `γ₁ … γ₅` to 2·10⁻¹⁵, and the necessary conditions hold (from `N = 96`
  at `L = 1.5`, `N = 192` at 1.75, as estimated before the run). The number of roots off the circle stops depending on `N` once `N` is
  large: 0 (`L = 0.25`), 0 (`0.5`, `N ≥ 48`), 4 (`0.75`, `N ≥ 24`), 12 (`1.0`, `N ≥ 24`), 20 (`1.25`, `N ≥ 32`), 36 (`1.5`, `N ≥ 96`),
  60 (`1.75`, `N ≥ 192`); at `L = 2.0` it is still growing at `N = 256` (98). So the off-circle roots belong to the `σ → 0` limit at
  fixed window, the hard-truncated transform `Ξ_L`, not to the sampling: refining the samples does not bring them back, and widening
  the window adds more. For `N ≤ 64` the off-circle roots that `polyroots` locates sit at angle `π` (the negative real axis, the edge of
  the period, `t = (π + iy)/σ`) at the large windows, and at smaller angles at `L ≤ 1.25`. (Reading, not checked here: the truncation
  `Φ·1_{[−L, L]}` gives `Ξ_L(t) ≈ Ξ(t) + O(Φ(L) sin(Lt)/t)`, and where the two terms are comparable, `t ≈ 4e^{2L}`, zeros leave the real
  line; the thesis's 325 found one such pair for `L = 0.8 … 1.3` inside `[0.5, 60] × [−4, 4]`.)
- **F positive, at the one window where the polynomial is on the circle at small `N`.** The six on-circle polynomials with `N ≤ 14` are
  all at `L = 0.25`, and each is a ferromagnet's diagonal partition function to round-off (residual ≤ 5.6·10⁻¹⁶, root angles to
  1.6·10⁻¹⁵, every `J > 0`, `J_min` 6·10⁻⁶ … 7.5·10⁻⁴, `J_max` 0.36 … 45.9). There the approximant is far from `Ξ` (`E` 0.67–0.73, its
  zeros 2.8–5.6 from `γ₁ … γ₅`): the window is too narrow to see the kernel.
- What this says about the route (reading): the door's input asks for ferromagnets whose approximants converge to `Ξ`; the sampled
  kernel with a hard window gives Lee–Yang polynomials (and, at `N ≤ 14`, ferromagnets) only at windows too narrow to approximate `Ξ`,
  and approximants of `Ξ` that are not Lee–Yang at the windows that do. This is a negative about this family (hard truncation of `Φ`,
  equally spaced samples, one site per sample), not about `XiIsLeeYangLimit`; a smooth taper of `Φ` at the window edge, which the plan's
  formula does not include, is the untested variant.
