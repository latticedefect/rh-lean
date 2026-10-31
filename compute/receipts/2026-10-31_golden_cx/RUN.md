# golden_cx -- 2026-10-31

## Proposal
- QUESTION: Tom's plan: does the golden stretch carry positivity with a constant, W_{x^φ}(h(·/φ)) ≥ c_x · W_x(h), c_x > 0?
- HYPOTHESIS: registered in proposal.md (commit 55ed210) before any computation.
- NODES: none (Lean side: intake/raw/plans_2026-10-31/golden_kernel/HcompIff.lean, KernelNotEventually.lean).

## Environment
`sage -python` (Sage 10.9: numpy 2.4.4, scipy 1.17.1, float64). Script `compute/sage/golden_cx/golden_cx.py` (committed before the run),
reusing jb_core's τ grid (T = 300) and the photon_norm ζ kernel.

## Commands (from the repository root)
    R=compute/receipts/2026-10-31_golden_cx
    sage -python compute/sage/golden_cx/golden_cx.py $R/data/golden_cx.json | tee $R/data/run.log

Wall clock 11:32:33 - 11:32:52 EDT (cap 30 min). No probe ran before the registered run. No deviation from the proposal.
Files: `data/golden_cx.json`, `data/run.log` (both committed).
