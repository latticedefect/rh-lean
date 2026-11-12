# rung_minus3 — run

- QUESTION: on the ladder of ζ_{ℚ(√−3)} = ζ·L(·, χ₋₃) (the field of the modular group's order-3 cycle), x = 2 … 20: does the photon-free ground state take the zeros in order, does the door form's ground state slide onto the first zero from above, and are the door's H2, H3 true at every level, as on ℚ(i)?
- NODES: none (context: the ℚ(i) route `RH.QiChain`, `RH.QiCheck`, `RH.QiCheck5` in intake; intake `RH.ConnesVSQuad.Wire.riemannHypothesis_of_weil_ground_states`)

## Proposal
Registered in `proposal.md` (commit 94b5c664) before any computation; script `compute/sage/rung_minus3/rung_minus3.py` committed in
317a1209 before its run (smoke test at `J = 10` in `.lake/rung3/`, not kept; it ran the zeros stage in full and showed `L(χ₋₃)`'s first
zero 8.0397).

**Correction to the proposal's disclosure.** It says nothing of `ℚ(√−3)` or `L(·, χ₋₃)` had been computed in this repository. That
is wrong; it was written without searching. `ζ_{ℚ(√−3)} = ζ · L(χ₋₃)` is `L(η₀)`, the photon target of the October work (the
hexagonal lattice `6ζL(χ₋₃)`; `Definitions/Def_RH_PhotonSector_Leta0.lean` and the `PhotonSector`, `PhotonRenorm`, `DualCancel` units).
Computed before: `2026-10-29_photon_limit` built its Weil form `Q_K` (conductor 3, pole term `+2vvᵀ`, checked against the zero sums of
`ζ` and `L(χ₋₃)` to `T = 1000`) on small fixed spans (16 cosines, 6 thesis functions) at three windows, `x = 46^{1/4}, 46^{1/2}, 46`
(photon-free minima 1.70/1.75, 0.017/0.028, ~0; full 0.057/0.067, `2.9·10⁻⁶/4.6·10⁻⁶`, `2.3·10⁻⁹`); `2026-10-26_far_left_zeros` and
`photon_limit` computed zeros of `L(χ₋₃)`; `2026-10-30_jitterbug` deformed the Epstein form from the square to the hexagonal lattice.
None of it concerns the hypotheses here (locks in order, the slide, the parity of the ground state), and none was read before the
registration. Reported, no verdict: at the two windows inside this ladder, this run's minima are below `photon_limit`'s, as a larger
basis must give (photon-free 1.54 and `4.5·10⁻³` against 1.70 and 0.017; full `3.4·10⁻²` and `6.0·10⁻⁷` against 0.057 and `2.9·10⁻⁶`).

**A display error in `RESULTS.md`.** The table's column "primes entering" is empty: the analyze stage tests `n − 1 < m < n`, which no
integer satisfies. The prime power that enters on `(n − 1, n]` is `m = n − 1` when it is one; the correct column is in the notes.
The verdict does not use it.

## Environment
`sage -python` (Python 3.14.3, numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1; macOS-26.5.1-arm64). 14 worker processes.

## Commands (repository root; R = this folder; S = the script; caches as `door_ground_states`)
    sage -python S zeros R/data/zeros.json
    sage -python S run .lake/breathing/cache64.json .lake/door/cache_odd64.json R/data/ladder.jsonl 64 70 360 3 <x = 2.000, 2.050, …, 20.000>
    sage -python S run .lake/breathing/cache64.json .lake/door/cache_odd64.json R/data/c1.jsonl 64 70 360 4 3.000,7.000,12.000
    sage -python S run .lake/breathing/cache64.json .lake/door/cache_odd64.json R/data/repro.jsonl 64 70 360 3 19.000,12.500,7.000,3.000
    sage -python S run .lake/breathing/cache80.json .lake/door/cache_odd80.json R/data/conv.jsonl 80 70 360 3 5.000,10.000,15.000,20.000
    sage -python S analyze R/data/ladder.jsonl R/data/c1.jsonl R/data/conv.jsonl R/data/repro.jsonl R/data/zeros.json \
        compute/receipts/2026-11-12_door_ground_states/data/ladder.jsonl compute/receipts/2026-11-12_breathing_ladder_2/data/ladder.jsonl R

## Files
`data/zeros.json`, `data/ladder.jsonl` (361 rows), `data/c1.jsonl` (3 rows, conductor 4), `data/repro.jsonl` (4), `data/conv.jsonl` (4,
`J = 80`), `data/analysis.json`, `data/run.log`; `RESULTS.md`.

Wall clock (EST): Thu Nov 12 18:19:32 – 18:36:34.
