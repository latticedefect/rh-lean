# kerr_235 -- 2026-10-31

## Proposal
- QUESTION: Tom ("2,3,5 is one kerr everthing else transfer orbots pro grade retro"): is the photon-free form of the cell
  {∞, 2, 3, 5} positive at every level, and does adding the primes 7, 11, 13, … one at a time keep it positive?
- HYPOTHESIS: registered in proposal.md (commit 1a5f0a0) before any computation.
- NODES: none (Lean side: `intake/raw/plans_2026-10-31/transfer/Transfer.lean`).

## Environment
`sage -python` (Sage 10.9: numpy 2.4.4, scipy 1.17.1, float64). Script `compute/sage/kerr_235/kerr_235.py` (committed before
the run), the photon_norm harness with the comb restricted to the powers of the primes in S.

## Commands (from the repository root)
    R=compute/receipts/2026-10-31_kerr_235
    sage -python compute/sage/kerr_235/kerr_235.py $R/data/kerr_235.json | tee $R/data/run.log

Wall clock 07:45:02 - 07:45:55 EDT (cap 30 min). No probe ran before the registered run. No deviation from the proposal.
Files: `data/kerr_235.json`, `data/run.log` (both committed).
