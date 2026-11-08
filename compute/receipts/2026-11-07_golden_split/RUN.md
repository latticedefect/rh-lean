# golden_split — 2026-11-07

## Proposal
`proposal.md`, commit a63b4880, registered before any computation.

## Environment
`sage -python` (SageMath 10.9, mpmath), Darwin 25.5.0. `widen_budget.py` sha256 prefix `0ba01622686a`, `golden_comb.py` `d283c7258723`
(unchanged since 8f60145f; full hashes in `data/script_sha256.txt`).

## Commands (from the repository root; S = the session scratchpad)
    sage -python compute/sage/widen_budget/widen_budget.py polys 80 $S/gs_cache80.json                    # 22 min, data/polys80.log
    sage -python compute/sage/golden_comb/golden_comb.py $S/gs_cache80.json compute/receipts/2026-11-07_golden_split/data/golden_split.jsonl 60,80 100 300 10,11,12,13,14,15,16,17,18,19,20

## Files
`proposal.md`, `RESULTS.md`, `log.txt`, `data/golden_split.jsonl` (22 rows), `data/polys80.log`, `data/script_sha256.txt`.
