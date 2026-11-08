# dedekind_gaussian_ladder — run

## Proposal
- QUESTION: along the ladder x = 3 … 12, is the pole-free ζ_{ℚ(i)} Weil form better conditioned than ζ's by at least an order of magnitude, λ^K(x) ≥ 10 λ(x) > 0 at every level where both are converged?
- HYPOTHESIS: registered in `proposal.md` (commit c3e455a2) before any computation: levels 3–6 converged and λ^K(x) ≥ 10 λ(x) > 0 at every converged level, with the controls λ^K ≥ λ, widen_budget's λ(3 … 6), arch_χ two ways, and the k_χ − k identity.
- NODES: RH_Stitch_TransferStep_widen_core, RH_Stitch_TransferStep_widen_core_iff, RH_Stitch_B2_autocorr_endpoint_zero (context only; no statement edited)

## Environment
`sage -python` (as `level_three_block`: Python 3.14.3, numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1; macOS-26.5.1-arm64). Repository commit at the
run: c3e455a2.

## Commands (from the repository root; S = the session scratchpad)
    sage -python compute/sage/widen_budget/widen_budget.py polys 80 $S/dg/cache80.json                         # 1837 s, data/polys80.log
    sage -python compute/sage/dedekind_gaussian/dedekind_gaussian.py check data/check.json
    sage -python compute/sage/dedekind_gaussian/dedekind_gaussian.py run $S/dg/cache80.json data/ladder.jsonl 80,60 100 300 3,4,5,6,7,8,9,10,11,12
    sage -python compute/sage/dedekind_gaussian/dedekind_gaussian.py run $S/dg/cache80.json data/ladder.jsonl 80 150 300 3,4,5,6,7,8,9,10,11,12
    sage -python compute/sage/dedekind_gaussian/dedekind_gaussian.py report data/ladder.jsonl data/check.json data/tables.md

Smoke test before the run (scratch, after the proposal commit): `polys 8`, `run … 8,6 30 60 3,4,5`, `check`, `report`; it reproduced
`level_three_block`'s `λ₀(N = 8) = 9.8438e−4`.

## Files
`data/polys80.log` (cache build), `data/run.log` (check and run stdout), `data/check.json` (the k_χ − k identity at 20 points, dps 50),
`data/ladder.jsonl` (30 rows: x = 3 … 12 × {J80 dps100, J60 dps100, J80 dps150}, 30 digits), `data/tables.md` (the report).
The cache `cache80.json` (47,004,680 bytes) is not in git; sha256 `85524b6c0bb34e32ef829e21543d5e8811f5bc35ef4ae6c708bbabc9ff9c9b23`
(bytes not reproducible: `imap_unordered` order, as recorded in `level_three_block/RUN.md`). Content check: λ(3 … 6) reproduce
`widen_budget` to 4 digits.

Wall clock (EST): proposal committed (c3e455a2); polys 15:08:15 – 15:38:53; check and runs 15:40:04 – 15:41:09.
