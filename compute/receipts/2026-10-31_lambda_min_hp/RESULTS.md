VERDICT: MIXED (run stopped by Tom at 12:24 during dps 100, N = 46). The floor is the quadrature, not the precision:
at N = 20 the 100-digit eigenvalues equal the 50-digit ones to every printed digit, with the same deviation 2.57e−38.
No resolved eigenvalue is negative at any (N, dps) run.

# lambda_min_hp — RESULTS

`W_zeta (pole in)`, 16-function span; dev = fine–coarse quadrature deviation; inertia (+, unresolved, −) at 10× dev.

| dps | N | λ₁ | λ₂ | λ₃ | dev | inertia |
|---|---|---|---|---|---|---|
| 50 | 20 | 3.55e−32 | 2.17e−26 | 5.90e−22 | 2.57e−38 | 16, 0, 0 |
| 50 | 46 | 1.14e−39 | 7.53e−34 | 5.42e−29 | 1.81e−38 | 15, 1, 0 |
| 50 | 100 | 1.26e−44 | 2.21e−38 | 2.20e−33 | 2.03e−38 | 14, 2, 0 |
| 100 | 20 | 3.55e−32 | 2.17e−26 | 5.90e−22 | 2.57e−38 | 16, 0, 0 |
| 100 | 46, 100 | not run (stopped) | | | | |

## Reading
- Registered rule: λ₁ unresolved at 100 digits ⇒ MIXED. Only N = 20 ran at 100 digits (λ₁ resolved there, as at 50);
  the identical deviation at both precisions shows more digits cannot resolve λ₁ at N = 46, 100: a finer quadrature would.
- Resolved eigenvalues are positive and fall geometrically with N (λ₁: 3.6e−32 at N = 20; λ₂: 2.2e−26 → 7.5e−34 → 2.2e−38).
