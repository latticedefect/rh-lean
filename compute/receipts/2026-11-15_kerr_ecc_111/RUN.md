# kerr_ecc_111 — run

- QUESTION: for elliptical and tilted orbits of a four-dimensional Kerr black hole, where are the three orbital frequencies proportional to `log 2, log 3, log 5`: which spin does an orbit of each eccentricity and tilt need, at the [111] tilt `arccos(1/√3)` in particular, and is any match on a hole with a horizon? (Tom: "why cicruclasr vs ellitical? 111 direction", "The orbit's tilt")
- NODES: none edited. Context: intake `RH.KerrComplexTime` (`golden_kerr`), intake `RH.GoldenResidue` (`residue`)

## Proposal
`proposal.md`, committed in 5b1d6811 (2026-11-15) before any computation of its quantities. The script was committed in
6460144c before the run; it was written and smoke-tested before the registration, on unregistered values only (listed in
the proposal's disclosure; three smoke runs, the last after the map's loops were restructured).

## Environment
Sage 10.9 (`sage -python`: Python 3.14.3, sympy 1.14.0, scipy 1.17.1, numpy 2.4.4), macOS 26.5.1 arm64.

## Commands (repository root)
    sage -python compute/sage/kerr_ecc_111/kerr_ecc_111.py compute/receipts/2026-11-15_kerr_ecc_111/data
Run: 2026-11-15 09:06:03–09:11:05 EST (301 s).

## Files
* `log.txt` (moved out of `data/`); `data/results.json`: controls K1–K4; `every_tilt` (1,339 matches: per tilt and coarse
  eccentricity, the spin and size of every matching orbit, with `E, L, Q`, turning radii, direction, both tilt measures);
  `tilt111` (388 matches at the fine eccentricities); `named_spins` (none found).
* Units `M = 1`.

## Differences from the proposal
None in the method. One gap noticed in the output: at tilt 55° the circular orbit (`e = 10⁻⁴`) of the natural order is not
listed, though its neighbours in eccentricity and the 111 tilt (54.74°) are; the solver missed that cell.
