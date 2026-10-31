# edge_scan -- 2026-10-30

## Proposal
- QUESTION: Tom ("why are we not solving RH"): does ζ sit at the edge of positivity of the window form at every level?
- HYPOTHESIS: registered in proposal.md (commit 35075d2) before any computation.
- NODES: none.

## Environment
`sage -python` (Sage 10.9: numpy 2.4.4, scipy 1.17.1, float64). Script `compute/sage/ground_state/edge_scan.py`.

## Commands (from the repository root)
    for a in 0.5476366937 0.75 1.0 1.25 1.5 1.75 2.0 (J = 40 + 30a), 7 in parallel:
      sage -python compute/sage/ground_state/edge_scan.py $a $J compute/receipts/2026-10-30_edge_scan/data/a$a.json

Wall clock: 21:22:30 – 21:22:34 EDT (1.7 – 2.3 s each; cap 30 min).
