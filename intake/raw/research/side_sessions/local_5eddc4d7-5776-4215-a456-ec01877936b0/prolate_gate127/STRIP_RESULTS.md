# The strip connection, tested (2026-10-20)

Scripts: `afe_test.sage`, `afe_zeros.sage` (Sage `@parallel`; exact ℤ[ω] coefficients; mpmath with 60
digits; `√p` in mp). Logs: `afe_<p>.log`, `afe_zeros_<p>.log`. Level p ≡ 2 mod 3, D = −108 (cubic ring
class η of conductor 6). L(η, s) = ζ_{ℚ(∛2)}/ζ, from Dokchitser.

## Checks
* **The dual vanishes on the window, exactly.** D(n) = ⟨P_η, B(n) W P_η⟩ = 0 for every n < N = p/|D|, at
  p = 5003, 20021, 50021 (cubic orthogonality).
* **The level's functional equation (Fricke) is exact.** The completed Λ(s) from the split Mellin integral
  does not depend on the split point A: relative error 8.5e−25, 8.4e−22, 4.6e−20. Exactly one choice of
  Frobenius-fixed CM point and sign passes; every other choice is wrong at order 1.
* **F_k → L(η, s) on the strip, locally uniformly.** |F − L| at fixed s:

| s | p = 5003 | p = 20021 | p = 50021 |
|---|---|---|---|
| 0.55 + 0i | 6.8e−5 | 1.3e−8 | 1.8e−12 |
| 0.55 + 8i | 2.2e−1 | 3.1e−4 | 9.0e−8 |
| 0.55 + 12i | 6.8e−2 | 1.3e−2 | 1.0e−5 |
| 0.55 + 16i | 8.1e−1 | 1.5e−1 | 5.8e−4 |
| 0.55 + 20i | 1.1 | 2.0e−1 | 1.6e−2 |

  The convergence front moves up in t like √p (the AFE cutoff √p/2π). Heights t ≈ 24–30 have not
  converged at 50021.
* **Zeros of F_k in Re s ≥ 0.55 (argument principle).** Rectangle [0.55, 1.5] × [0.5, 30]: 13, 2, 3. Split at t = 20:

| p | zeros, t < 20 | zeros, 20 ≤ t ≤ 30 |
|---|---|---|
| 20021 | 1 (max phase step 1.14) | 2 (step 3.04, near boundary) |
| 50021 | **0** (step 0.69) | 3 (step 2.20) |

  The converged region empties out. The remaining zeros sit above the convergence front and escape upward
  as p grows. This is the local zero-freeness hypothesis `hzf` of
  `CMStrip.LFunction_ne_zero_of_strip_levels`, observed on t < 20.

## Lean (commit 4cf08c05b)
`CMStrip.strip_tendsto` and `CMStrip.LFunction_ne_zero_of_strip_levels` are proved with standard axioms.
Remaining inputs:
1. the `StripLevel` data per level (Deligne bound, CM window, vanishing dual, Fricke identity), all
   verified numerically above;
2. `hzf`, local zero-freeness at all heights, which is RH-strength.

Scope: η of order ≥ 3 (GRH for these L(η, s)), not ζ itself.
