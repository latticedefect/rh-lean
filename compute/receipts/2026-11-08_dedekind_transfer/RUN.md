# dedekind_transfer — run

## Proposal
- QUESTION: does K2 or K3 hold for the ℚ(i) form at every converged step over a range of at least three consecutive steps in n = 2 … 11?
- HYPOTHESIS: registered in `proposal.md` (commit 0b177a27) before any computation: K3 holds at every step where it is converged, over at least three consecutive converged steps; controls: ζ reproduction of widen_budget at n = 2, 3, 4, residuals < 1e−40, the dedekind_gaussian_ladder minima.
- NODES: RH_Stitch_TransferStep_widen_core, RH_Stitch_TransferStep_widen_core_iff, RH_Stitch_B2_autocorr_endpoint_zero (context only; no statement edited)

## Environment
`sage -python` (Python 3.14.3, numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1; macOS-26.5.1-arm64). Repository commit at the run: 0b177a27.

## Commands (from the repository root; S = the session scratchpad)
    sage -python compute/sage/dedekind_gaussian/dedekind_transfer.py run $S/dg/cache80.json data/transfer_K.jsonl 80,60 150 300 K 2,3,4,5,6,7,8,9,10,11
    sage -python compute/sage/dedekind_gaussian/dedekind_transfer.py run $S/dg/cache80.json data/transfer_K.jsonl 80 100 300 K 2,3,4,5,6,7,8,9,10,11
    sage -python compute/sage/dedekind_gaussian/dedekind_transfer.py run $S/dg/cache80.json data/transfer_Z.jsonl 80 150 300 Z 2,3,4
    sage -python compute/sage/dedekind_gaussian/dedekind_transfer.py report data/transfer_K.jsonl data/transfer_Z.jsonl \
        compute/receipts/2026-11-01_widen_budget/data/widen_budget.jsonl compute/receipts/2026-11-08_dedekind_gaussian_ladder/data/ladder.jsonl data/tables.md

The cache is the one built for `dedekind_gaussian_ladder` (`widen_budget.py polys 80`, 47,004,680 bytes, sha256
`85524b6c0bb34e32ef829e21543d5e8811f5bc35ef4ae6c708bbabc9ff9c9b23`, not in git). Smoke test before the run (scratch, after the
proposal commit): `run … 8 30 60 K 2,3,4,5`, `run … 8 30 60 Z 2,3`, `report`.

## Files
`data/run.log` (stdout), `data/transfer_K.jsonl` (30 rows: n = 2 … 11 × {J80 dps150, J60 dps150, J80 dps100}, 30 digits),
`data/transfer_Z.jsonl` (3 rows, mode Z), `data/tables.md` (the report).
