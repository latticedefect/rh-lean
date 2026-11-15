# slot_rule — run

- QUESTION: one slot per prime: at an extremal Myers–Perry cell of even dimension, with the planes allowed unequal spins, are the slot frequencies of a circular orbit (the half, each other plane, the orbit's own plane) proportional to `log 2, log 3, log 5` at `N = 6` and to `log 2, log 3, log 5, log 7` at `N = 8`, on a stable orbit, and how often do random numbers fit as well? (Tom: "well it tells you something", "its 6 dimensions but we get 8 as time is emergents 111 8", "Yes, test it")
- NODES: none edited. Context: intake `thesis_lean_framework` `myers_perry_spin_rank`; sealed `RH.WilsonPencil`; intake `RH.IharaKM`, `RH.HurwitzWilson`

## Proposal
`proposal.md`, committed in 7c07af94 (2026-11-15) before any computation of its quantities. The script was committed in
369cd00c before the run; it was written and smoke-tested before the registration on unregistered targets and points
(the proposal's disclosure).

## Environment
Sage 10.9 (`sage -python`: Python 3.14.3, sympy 1.14.0, scipy 1.17.1, mpmath 1.4.1, numpy 2.4.4), macOS 26.5.1 arm64.

## Commands (repository root)
    sage -python -u compute/sage/slot_rule/slot_rule.py compute/receipts/2026-11-15_slot_rule/data
    sage -python -u compute/sage/slot_rule/slot_posthoc.py compute/receipts/2026-11-15_slot_rule/data/posthoc.json     # after the run
Run: 2026-11-15 10:45:14–10:47:02 EST (108 s). Seed 20261115.

## Files
* `log.txt` (moved out of `data/`); `data/results.json` (controls S1–S3; every solution found at `N = 6` and `N = 8` with
  spins, radii, stability, frequencies; the two chance rates; the script's verdict).
* `data/posthoc.json` and `compute/sage/slot_rule/slot_posthoc.py`: after the run, not registered (below).

## Differences from the proposal, and two defects of mine found after the run
* **The registered solver missed the `N = 6` solution of the primary assignment.** It accepts a grid cell only when both
  equations change sign inside it; the solution lies `6·10⁻⁵` in `r_e` from the equal-spin end, where the two zero sets
  cross between grid lines. `results.json` therefore has `F6_count = 0`. The post hoc search (every grid point with
  mismatch below 0.03 on a finer grid as a starting point, the same equations and tolerance) finds it; at `N = 8` it finds
  one of the run's two primary stable solutions and not the other, so the two searches are complementary and neither is
  complete.
* **The chance rates are lower bounds for the same reason,** and were computed on the coarser grids the proposal names
  (on which the primes' own `N = 6` solution is also missed: 0 found).
* **The flag `outermost` in `results.json` is unreliable:** it was evaluated from `r_e(1 + 10⁻⁹)`, below rounding. `Π(r) − r`
  is convex, so a double root is always the outermost; recomputed from `r_e(1 + 10⁻⁴)` every solution passes. The script's
  `F8_count = 1` used the flag; both primary stable solutions at `N = 8` count.
* None of this changes the verdict by the registered rule (MIXED).
