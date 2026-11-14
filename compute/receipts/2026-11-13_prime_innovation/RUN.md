# prime_innovation — run

- QUESTION: on translates of a cubic B-spline (Weil's form, pole included, Levinson's recursion in exact arithmetic), for each integer n ≤ 24: which weights may a point mass at lag log n carry with the form staying positive through n's entry, given the lags below it; where is the true weight Λ(n)n^{−1/2} in that interval; which parity sector closes each end; and does the pinning sharpen with n? (Tom: "the margins adn the how it grows/shrinsk is shere the rh is hiding", "Go for the gusto"; hints H97, H30)
- NODES: RH_Stitch_TransferStep_weilForm_succ_eq (context only; no statement edited; intake RH.CrossPairing.weilSB_of_disjoint_kernel is the column's formula)

## Proposal
Registered in `proposal.md` (commit 00b478c5) before any computation. Script `compute/sage/prime_innovation/prime_innovation.py`
committed in 75bcb93a before its run. Smoke test between the two commits, off the registered grid only: spacing 0.02, lags to
level 4.2, dps 60 (`.lake/prime_innovation/smoke.json`, not kept): it ran and printed intervals for 2, 3, 4, 2.5, 3.5 (all closed
even above and odd below; `h = 0.064, 1.0·10⁻³, 1.9·10⁻⁴`). After it, before the script's commit: two bug fixes (a non-integer
position was not JSON-serialisable; the primes-{2, 3} control's weight function was rewritten) and a print format.

## Environment
`sage -python` (Python 3.14.3, mpmath 1.4.1; macOS-26.5.1-arm64), five processes at once.

## Commands (repository root; S = the script, R = this folder, W = compute/receipts/2026-11-04_weil_levinson/levinson.json)
    sage -python S old  0.05 150 W R/data/old_005.json      > R/data/old_005.log
    sage -python S old  0.1  150 W R/data/old_01.json       > R/data/old_01.log
    sage -python S grid 0.008 13 12 150 R/data/grid_008_150.json > R/data/grid_008_150.log
    sage -python S grid 0.008 13 12 300 R/data/grid_008_300.json > R/data/grid_008_300.log
    sage -python S grid 0.004 25 24 150 R/data/grid_004_150.json > R/data/grid_004_150.log

Wall clock (EST): Fri Nov 13 20:52 – 21:01:01 (`data/finished.txt`); the longest, δ = 0.004, 494 s (column 473 s).

## Files
`data/grid_*.json`: spacing, lags, `T(0)`, the levels `x_k`, `E_k`, `γ_k` (30 digits) and one row per position (block lags,
true weight, `c⁺`, `c⁻`, `ĉ`, `h`, `p`, the sector and `γ` at each end, the margin kept and max `|γ|` in the block);
`data/old_*.json`: the comparison with `weil_levinson` (C1, H1, the three controls, the interval at `n = 5`); the `.log` files:
the printed lines.

## Differences from the proposal
* C4 failed as registered; `compute/sage/prime_innovation/check_interval.py` (the interval at `n = 5`, δ = 0.05, against the
  eigenvalues of the Toeplitz matrix) was written and run after the run. Its output is quoted in `RESULTS.md`.
* The tables, the H4 slopes, the comparison of the two spacings and the per-block margins in `RESULTS.md` were computed after
  the run from the stored json (inline `sage -python`, nothing recomputed).
