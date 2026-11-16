# odd_three_sizing — run

- QUESTION: does the level-2 odd-sector method (`RH.DoorH3.oddBound_two`: the door's form diagonal in the Fourier basis of period
  `2 log x`, a constant tail bound, a Gram certificate on the low modes) reach level 3, where the prime 2 enters and the measured
  margin is `1.49·10⁻⁵`, and with how many modes? (Tom: "Odd-sector sizing run")
- NODES: none edited. Context: sealed `RH.LevinsonStep.riemannHypothesis_of_oddPos_three_of_cross`, `RH.OddSectorTwo.oddSector_two_ge`,
  `RH.OddSectorTwo.riemannHypothesis_of_cross_two` (`Vendor/Whole/Nov13/OddSectorTwo.lean`), `RH.DoorH3.oddBound_two`
  (`Vendor/Whole/Nov12/OddSector.lean`).

## Proposal
`proposal.md`, committed in a6030543 before any computation; addendum A (after a smoke test at reduced sizes, before the run) in
ad9e9bd9; the script `compute/sage/odd_three_sizing/odd_three_sizing.py` in 738e88c4, before the run.

## Environment
Sage 10.9 (`sage -python`: Python 3.14.3, numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1), macOS-26.5.1-arm64. One process.

## Command (repository root)
    sage -python compute/sage/odd_three_sizing/odd_three_sizing.py compute/receipts/2026-11-16_odd_three_sizing/data
Run: 2026-11-16 10:12:02–10:19:19 EST (437 s wall), at commit 738e88c4. The script writes `log.txt`, `RESULTS.md` and
`results.json` into the folder it is given; `log.txt` and `RESULTS.md` were moved up to this folder after the run, `results.json`
(383 KB) stays in `data/`. Parameters: `NGRID = 2²¹`, `d_k` by DCT for `k ≤ 10⁵`, `K = 2 … 200`, `J = 400, 500, 600`, sine sums to
`m = 4·10⁶`; levels `x = 2, 2.25, 2.5, 2.75, 3`.

## Differences from the proposal
None beyond addendum A. `RESULTS.md`'s last section ("Reading") is written by hand after the run; everything above it is the script's.
