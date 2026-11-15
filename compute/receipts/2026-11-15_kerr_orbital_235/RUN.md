# kerr_orbital_235 — run

- QUESTION: are `log 2, log 3, log 5` proportional to the three orbital frequencies (radial, vertical, azimuthal) of an equatorial circular geodesic of a Kerr black hole of the record's ladder (`a/M = 2√(D−1)/D`), for some rung `D ≥ 2` and radius outside the horizon, and if not where is the mismatch least? (Tom: "what if the RH and the 3 frequenscies is just M, Q , J into graviational waves", "try the oritbtial frequenesies from the kerr but it will change based on dimension and their interaction")
- NODES: none edited. Context: intake `RH.KerrComplexTime`, `RH.KerrModeMap`, `RH.KerrSuperradiance`

## Proposal
`proposal.md`, committed in 3cfa9087 (2026-11-15) before any computation. The script was committed before the run; its only
earlier execution was a smoke run of the control routines at `a = 0.3, 0.7`, `D = 3, 7` (not registered values).

## Environment
Sage 10.9 (`sage -python`: Python 3.14.3, numpy 2.4.4, scipy 1.17.1), macOS 26.5.1 arm64.

## Commands (repository root)
    sage -python compute/sage/kerr_orbital_235/kerr_orbital_235.py compute/receipts/2026-11-15_kerr_orbital_235/data
Run: 2026-11-15 00:50:39–00:51:13 EST (34 s).

## Files
`log.txt`; `data/results.json` (controls; per assignment and spin sign the least mismatch on the ladder with its rung and
radius, the photon orbit and innermost stable orbit there, the mismatch at the named rungs; the exact solutions in `(a, x)`).

## Differences from the proposal
None. The epicyclic formulas are from memory (no source opened); control C2 checks the radial one against the closed form
of the innermost stable orbit to `2·10⁻¹⁴`.
