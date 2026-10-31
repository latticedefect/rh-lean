# balaban_pocket — RESULTS

VERDICT: MIXED — the naive Bałaban split (bulk margin + low-dimensional pocket, blocked by dilation) fails on two of three
counts. P1 (small field) holds marginally: the bulk margin (first eigenvalue above 1e−2) is `0.069, 0.040, 0.023, 0.059,
0.061, 0.056, 0.014, 0.019` at `x = 2.99, 4.48, 7.39, 8.94, 12.2, 20.1, 33.1, 54.6` — always ≥ 1e−2, but falling over the last
four levels. P2 NEG: the near-null pocket is not low-dimensional — `n(1e−4) = 7, 7, 9, 10, 13, 21, 29, 38` against
`J = 56 … 100` (a third of the window space at 54.6), `n(1e−6)` close behind (5 … 35). P3 NEG: the dilated pocket is not
inside the next pocket: maximal principal angles `1.571, 1.555, 1.542` rad for `2.99 → 8.94, 4.48 → 20.1, 7.39 → 54.6`.
`λ_min` at the float floor at every level (PSD).

## Reading
* The large field is a fixed fraction of the window space, not a few directions: by the explicit formula, `W(g)` is a sum of
  `|ĝ(γ)|²` over the zeros, and a growing family of windows makes `ĝ` small at every zero they resolve. A Bałaban-type
  control has to handle a pocket of dimension `∝ J`, not `O(1)`.
* Dilation is the wrong blocking map: it rescales frequency and the zeros do not rescale, so the pocket rotates out
  (angles ≈ π/2). An arithmetic blocking (built from the primes / Hecke structure, e.g. log-shifts by `log p`) is the
  natural replacement; not tested.
