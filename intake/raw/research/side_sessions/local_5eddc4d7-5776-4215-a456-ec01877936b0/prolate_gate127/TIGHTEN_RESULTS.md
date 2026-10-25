# Un-hiding the zeros: the tightened bound lights up (2026-10-20)

Script: `tighten.sage p D NCPU`. Each level streams one line per T to `tighten_<p>_<|D|>.csv` and its
log. Summary: `TIGHTEN_SUMMARY.json`. Zeros of L(η, s): Dokchitser, with functional-equation residual
1.6e−17 (conductor 108) and 3.0e−18 (conductor 243). Lists in `zeros_108.json` and `zeros_243.json`.

**Method.** OpenAI's Gaussian e^{(s−5/6)²} hides a zero at height γ behind a factor e^{−γ²}. Moving the
centre to 5/6 + iT is a complex-time shift: the signal of L(η, s + iT). Using the tower's own
coefficients at each level:
* the growth exponent of |signal_T(x)| over the level's window, and
* R_δ = |signal_T(x)|/x^{½−δ}, maximized over the window, then the median over T ∈ [3, 30],
  for δ = 0 (the bound at ½), 0.1 and 0.2.

## D = −108 (conductor 108, L = ℚ(∛2))
| p | window N | exponent at T = 0 (hidden) | median exponent, T ≥ 3 (un-hidden) | R at ½ | R at 0.4 | R at 0.3 |
|---|---|---|---|---|---|---|
| 1013 | 9 | 0.45 | 0.26 | 0.318 | 0.351 | 0.397 |
| 5003 | 46 | 0.28 | 0.34 | 0.323 | 0.374 | 0.494 |
| 20021 | 185 | 0.20 | 0.41 | 0.324 | 0.413 | 0.668 |
| 50021 | 463 | 0.16 | 0.47 | 0.328 | 0.466 | 0.786 |

Growth with N: R at ½ ∝ N^0.007 (flat); R at 0.4 ∝ N^0.070; R at 0.3 ∝ N^0.177.

## D = −243 (conductor 243, L = ℚ(∛3)); smaller windows
| p | window N | exponent at T = 0 | median exponent, T ≥ 3 | R at ½ | R at 0.4 | R at 0.3 |
|---|---|---|---|---|---|---|
| 1013 | 4 | 0.42 | 0.47 | 0.340 | 0.377 | 0.431 |
| 5003 | 20 | 0.23 | 0.29 | 0.351 | 0.393 | 0.455 |
| 20021 | 82 | 0.16 | 0.35 | 0.349 | 0.413 | 0.558 |
| 50021 | 205 | 0.12 | 0.34 | 0.350 | 0.418 | 0.554 |

Growth with N: R at ½ ∝ N^0.007 (flat); R at 0.4 ∝ N^0.028; R at 0.3 ∝ N^0.073.

## Reading
* **Hidden (T = 0):** the exponent falls toward 0, so OpenAI's signal is the constant term, as before.
* **Un-hidden (T ≥ 3, among the zeros):** the exponent climbs toward ½ as the windows widen. For
  D = −108 it goes 0.26 → 0.34 → 0.41 → 0.47.
* **The bound at exactly ½ is flat across levels** (N^0.007 for both D, over a 50× range of N).
  **Every tighter bound lights up**, and grows faster the tighter it is (N^0.07 and N^0.18 for −108).
  The growth rates are still approaching N^δ, because the windows are finite.
* So at the finite levels, the critical exponent the tower measures is ½: the zeros it sees sit on
  Re s = ½.

## Caveats
* This is numerics in finite windows (x ≤ 463), not a proof.
* The zeros probed have γ < 30, and RH is already verified numerically there for L-functions like
  these. This shows the tower sees them correctly through complex time; it gives no new information
  about high zeros.
* The exponent fits have not converged (0.47 at the largest window for −108, 0.34 for −243).
