# golden_comb — 2026-11-07

## Proposal
`proposal.md` and `compute/sage/golden_comb/golden_comb.py`, commit 8f60145f, registered before any computation.

## Environment
`sage -python` (SageMath 10.9, mpmath), Darwin 25.5.0. `widen_budget.py` sha256 prefix `0ba01622686a`, `golden_comb.py` `d283c7258723`
(full hashes in `data/script_sha256.txt`).

## Commands (from the repository root; S = the session scratchpad)
    sage -python compute/sage/widen_budget/widen_budget.py polys 60 $S/gc_cache60.json                    # 236 s, data/polys60.log
    sage -python compute/sage/golden_comb/golden_comb.py $S/gc_cache60.json compute/receipts/2026-11-07_golden_comb/data/golden_comb.jsonl 40,60 100 300 3,4,5,6,7,8,9,10

## Files
`proposal.md`, `RESULTS.md`, `log.txt`, `data/golden_comb.jsonl` (16 rows), `data/polys60.log`, `data/script_sha256.txt`.
ζ's comparison values: `compute/receipts/2026-11-01_widen_budget/data/widen_budget.jsonl` (J = 60, dps 150).
