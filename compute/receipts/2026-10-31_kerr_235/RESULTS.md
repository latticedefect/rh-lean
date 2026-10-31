VERDICT: NEG. The cell {2, 3, 5} is photon-free positive only at the levels where it is already all of ζ's primes
(x = 2.99, 4.48: λ_free = 1e−12, 1e−10). At x = 7.39 it is −8.8e−3, and it falls to −0.53, −0.84, −1.10, −1.34 at
x = 12.2 … 54.6. Adding the primes one at a time does not transfer positivity: every intermediate set S_P with P below the
largest prime under x is negative, at every level; positivity appears only at the complete set (λ_free at the float floor,
−4e−16 … −2e−14).

# kerr_235 — RESULTS

## A: the cell {2, 3, 5} (all prime powers of 2, 3, 5; no other prime)
| x | 2.99 | 4.48 | 7.39 | 12.18 | 20.09 | 33.12 | 54.60 |
|---|---|---|---|---|---|---|---|
| λ_free | 1.1e−12 | 1.0e−10 | −8.8e−3 | −0.534 | −0.844 | −1.099 | −1.336 |

At x < 7 the cell is the full comb, so the first two columns are ζ itself.

## B: the transfer S_P = {primes ≤ P}
| x | P = 5 | 7 | 11 | 13 | 17 | 19 | 23 | 29 | 31 | 37 | 41 | 43 | 47 | 53 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 7.39 | −8.8e−3 | **−3.8e−16** | | | | | | | | | | | | |
| 12.18 | −0.534 | −0.158 | **−4.7e−15** | | | | | | | | | | | |
| 20.09 | −0.844 | −0.615 | −0.478 | −0.259 | −0.127 | **−4.5e−15** | | | | | | | | |
| 33.12 | −1.099 | −0.888 | −0.728 | −0.828 | −0.710 | −0.480 | −0.272 | −0.205 | **−1.0e−14** | | | | | |
| 54.60 | −1.336 | −1.033 | −1.051 | −0.888 | −1.148 | −0.878 | −0.845 | −0.678 | −0.681 | −0.599 | −0.480 | −0.318 | −0.024 | **−2.2e−14** |

Bold: the complete set (ζ). Every non-bold entry is below −1e−6.

## Reading
- **All or nothing.** At each level positivity holds for the complete set of primes below x and for no proper initial
  segment. The last missing prime still costs a definite amount (47 missing at x = 54.6: −2.4e−2).
- **Not monotone.** Adding a prime can make it worse: at x = 33.12, adding 13 moves −0.728 → −0.828; at x = 54.6, adding
  11 (−1.033 → −1.051), 17 (−0.888 → −1.148) and 31 (−0.678 → −0.681). So no prime-by-prime transfer can preserve positivity:
  the intermediate states are not positive and do not improve step by step.
- With the Lean `transfer_attempt` (the open goal is the windows that widen): positivity at a level needs every prime up
  to that level at once. This is the window-side form of edge_scan's measure-zero condition (λ = 1 ± 1e−10).
- Not tested: a specific orbit / prograde–retrograde rule other than the cosine pair (no formula given); a cell other than
  {2, 3, 5}.

## Scope (added 2026-10-31, after Tom: "one kerr holds all the primes together you barely read the previous work")
This run tests the prime-by-prime (incoherent) reading of the message, which the thesis itself already excludes
(`intake/raw/thesis_rh/GOLDEN_KERR_PACKING_INTERFERENCE_2026-09-12.md`: "not the diagonal profile or one-scalar-per-level
ansatz"). It does not test the Kerr packing wave: one coherent wave over every tooth `n < P`, summed before squaring, in two
orientations with shares `P/(P+n)` and `n/(P+n)` (`GOLDEN_HORIZON_MIRROR_BOOST_2026-09-12.md`). The all-or-nothing finding is
consistent with that picture. The verdict stands for the reading tested.
