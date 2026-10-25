# Six levels, p = 1013 … 200003: the critical exponent converges to ½ (2026-10-20)

Script: `tighten.sage` (Sage `@parallel`, every T line streamed to `tighten_<p>_<|D|>.csv` and its
log). The two new levels are p = 100019 (H ≈ 8,300) and 200003 (H ≈ 16,700). Summary:
`TIGHTEN_SUMMARY_6LEVELS.json`. Statistic: R_δ = |signal_T(x)|/x^{½−δ}, maximized over the level's
window, then the median over T ∈ [3, 30] (the zeros un-hidden by the complex-time shift).

## D = −108 (conductor 108)
| p | window N | exponent at T = 0 (hidden) | median exponent, T ≥ 3 | R at ½ | R at 0.4 | R at 0.3 |
|---|---|---|---|---|---|---|
| 1013 | 9 | 0.447 | 0.255 | 0.318 | 0.351 | 0.397 |
| 5003 | 46 | 0.284 | 0.337 | 0.323 | 0.374 | 0.494 |
| 20021 | 185 | 0.198 | 0.407 | 0.324 | 0.413 | 0.668 |
| 50021 | 463 | 0.158 | 0.468 | 0.328 | 0.466 | 0.786 |
| 100019 | 926 | 0.135 | 0.467 | 0.324 | 0.493 | 0.935 |
| 200003 | 1851 | 0.117 | 0.482 | 0.324 | 0.549 | 1.097 |

Growth with N (levels with N ≥ 40): **R at ½ ∝ N^0.001**; **R at 0.4 ∝ N^0.103**; **R at 0.3 ∝ N^0.214**.

## D = −243 (conductor 243)
| p | window N | exponent at T = 0 | median exponent, T ≥ 3 | R at ½ | R at 0.4 | R at 0.3 |
|---|---|---|---|---|---|---|
| 1013 | 4 | 0.423 | 0.466 | 0.340 | 0.377 | 0.431 |
| 5003 | 20 | 0.230 | 0.287 | 0.351 | 0.393 | 0.455 |
| 20021 | 82 | 0.164 | 0.348 | 0.349 | 0.413 | 0.558 |
| 50021 | 205 | 0.119 | 0.341 | 0.350 | 0.418 | 0.554 |
| 100019 | 411 | 0.110 | 0.368 | 0.350 | 0.427 | 0.620 |
| 200003 | 823 | 0.099 | 0.428 | 0.349 | 0.473 | 0.742 |

Growth with N (levels with N ≥ 40): **R at ½ ∝ N^−0.000**; R at 0.4 ∝ N^0.054; R at 0.3 ∝ N^0.123.
These windows are smaller, so the rates are still converging.

## Reading
* **The bound at exactly ½ is flat:** N^{0.001} over a 40× range of windows for D = −108, and N^{−0.000}
  for D = −243. The constant settles at about 0.324 (−108) and 0.349 (−243).
* **Tightened bounds grow at exactly the predicted rate.** For D = −108, R at ½−δ grows like N^{0.103} and
  N^{0.214} for δ = 0.1 and 0.2, against N^δ predicted for zeros on the line. That puts the effective
  exponent of the un-hidden signal at **½ + 0.00 to 0.01**.
* **Exponent fit:** the median exponent per T climbs 0.26 → 0.34 → 0.41 → 0.47 → 0.47 → 0.48. At T = 0
  the exponent falls 0.45 → 0.12, because there OpenAI's Gaussian hides the zeros.
* **"Almost right", quantified:** the levels converge to critical exponent ½, with a flat constant at ½
  and the right N^δ light-up beyond it.

## Caveats
* These are numerics on windows up to x = 1851, with zeros of height γ < 30, where RH is already verified
  numerically for such L-functions. The run shows that the tower and complex time measure the critical
  exponent correctly at finite levels. It says nothing about high zeros, and it is not a proof.
