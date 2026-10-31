# dh_window -- 2026-10-30

## Proposal
- QUESTION: Tom ("why are we changing", "we're on a macbook with multi-threading"): does the window form's ground-state
  eigenvalue detect the Davenport–Heilbronn function's zero off the line, with L(s, χ₋₄) and ζ as controls?
- HYPOTHESIS: registered in proposal.md (commit 2fe476f) before any computation; two implementation repairs (orthogonal
  Jacobi basis; tighter quadrature) recorded in the proposal and committed before the registered runs.
- NODES: none.

## Environment
`sage -python` (Sage 10.9: numpy 2.4.4, scipy 1.17.1, float64). Script `compute/sage/ground_state/dh_window.py`.

## Commands (from the repository root)
    R=compute/receipts/2026-10-30_dh_window
    for f in DH L4 Z; for a in 1 … 5 (step 0.5); J in {40+30a, 60+30a}: (54 runs, xargs -P 8)
      sage -python compute/sage/ground_state/dh_window.py $f $a $J $R/data/${f}_a${a}_J${J}.json

Wall clock: 21:18:16 – 21:18:41 EDT (54 runs, 8 in parallel, 1.4 – 3.1 s each; cap 45 min). Probes before the run: ζ at
the 2.99 window, J = 20, 30, 40, 60 (scratch, reported in the proposal's repair notes).
