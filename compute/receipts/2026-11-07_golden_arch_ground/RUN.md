# golden_arch_ground — 2026-11-07

## Proposal
`proposal.md`, commit a4598515, registered before any computation.

## Environment
`sage -python` (SageMath 10.9, mpmath), Darwin 25.5.0. Script `compute/sage/widen_budget/widen_budget.py`, unchanged,
sha256 prefix `0ba01622686a` (full hash in `data/script_sha256.txt`).

## Commands (from the repository root; S = the session scratchpad)
    sage -python compute/sage/widen_budget/widen_budget.py polys 60 $S/ga_cache60.json                     # 239 s, data/polys60.log
    sage -python compute/sage/widen_budget/widen_budget.py run $S/ga_cache60.json compute/receipts/2026-11-07_golden_arch_ground/data/golden_arch.jsonl 40,60 100 300 0 2,3
    sage -python compute/sage/widen_budget/widen_budget.py run $S/ga_cache60.json compute/receipts/2026-11-07_golden_arch_ground/data/validation.jsonl 60 100 300 1 2

## Files
`proposal.md`, `RESULTS.md`, `log.txt` (run output), `data/golden_arch.jsonl` (4 rows), `data/validation.jsonl` (1 row),
`data/polys60.log`, `data/script_sha256.txt`. The polynomial cache is in the scratchpad (regenerable by the first command).
