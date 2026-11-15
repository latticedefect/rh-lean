# mp_orbital_235 — run

- QUESTION: dimension by dimension (4 to 11, and the record's equal-spin cells at 16 and 24), where are `log 2, log 3, log 5` proportional to three frequencies of a circular orbit of a Myers–Perry black hole (one spin, or every axis spinning equally): where are the frequencies real, where are the exact matches, and how close is each extremal equal-spin cell? (Tom: "try the oritbtial frequenesies from the kerr but it will change based on dimension and their interaction", "Yes, test it", "vs. findingin the path or potential")
- NODES: none edited. Context: intake `RH.KerrComplexTime` (`myersPerry_at_most_one_horizon`), intake `thesis_lean_framework` `myers_perry_spin_rank`

## Proposal
`proposal.md`, committed in 313cd023 (2026-11-15) before any computation. The script was committed in 1bf39a71 before the
run; its only earlier executions were two smoke runs at `d = 12` and at unregistered points of `d = 4`
(`(a/M, r/M) = (0.3, 7), (0.3, 9)`), output in a scratch folder.

## Environment
Sage 10.9 (`sage -python`: Python 3.14.3, sympy 1.14.0, scipy 1.17.1, mpmath 1.4.1, numpy 2.4.4), macOS 26.5.1 arm64.

## Commands (repository root)
    sage -python compute/sage/mp_orbital_235/mp_orbital_235.py compute/receipts/2026-11-15_mp_orbital_235/data
    sage -python compute/sage/mp_orbital_235/mp_posthoc.py compute/receipts/2026-11-15_mp_orbital_235/data/posthoc.json     # after the run
Run: 2026-11-15 07:20:58–07:35:45 EST (839 s, 13 minutes of it the direct integration of control C3). Seed 20261115.

## Files
* `log.txt` (the run's printed lines; moved out of `data/`); `data/results.json` (controls C1–C4; M1 per dimension, case
  and direction; M2, the 46 exact matches; M3, every choice at each extremal cell; the script's verdict).
* `data/posthoc.json` and `compute/sage/mp_orbital_235/mp_posthoc.py`: written after the run, not registered: the diagnosis
  of the two failed controls and two checks on the equal-spin family.
* Units: `μ = 1`, lengths in `μ^{1/(d−3)}`; at `d = 4`, `M = ½`.

## Differences from the proposal
* **A guard that is not in the proposal, and is a mistake of mine.** The script accepts an orbit only where
  `∂g_φφ/∂r > 0`. Circular geodesics exist where it is negative (small radius at large spin). The guard removed 0 points
  in case B and at `d = 4` with a horizon, 3,026 to 94,344 of 480,000 points with a horizon in case A (`d = 5 … 11`), and 0
  (`d = 5`) to 2,035 (`d = 24`) in case E (`data/posthoc.json`). Control C1 caught it. Everything said about cases A and E is
  about the part of the grid that was examined.
* **Directions** are the two roots of the orbit equation; "prograde" is the root `(−A₁ + √·)/A₂`, which is the co-rotating
  one where `∂g_φφ/∂r > 0`.
* **C4's reference radius.** The registered `((5 + √10)/4)^{1/3}` is what a page reader returned for Igata's eq. (65),
  twice. Two computations here give `((5 + 2√10)/4)^{1/3}`. I have not seen the PDF.
* The chance rate of F1 was not computed: no extremal cell reached `10⁻³`.
* The extremal cell at `d = 4` is case A at `a = M`. Nine matches on radially unstable orbits were not refined to 30 digits
  (the refinement takes the square root of the radial value); they are from the double-precision solve, residual below `10⁻⁹`.
* C3 (ii) used spin `2.0`, the first of its list with a stable window (`0.716 ≤ r ≤ 2.574`), at `r = 1.6449`.
