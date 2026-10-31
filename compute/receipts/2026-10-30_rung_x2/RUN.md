# rung_x2 -- 2026-10-30

## Proposal
- QUESTION: Tom ("go at the x < 2 rung in lean"; "do the quick lean check"): the band theorem's `hM` margin at prime-free
  bases `x₀ ∈ {1.5, 1.8, 1.99}`, `T ∈ {8, 10, 12, 15, 20}`, `J ≤ 20`.
- HYPOTHESIS: registered in proposal.md (commit 7b562e9) before any computation; POS = feasible at 1.99 with `J ≤ 12`, `λ_min ≥ 1e−3`.
- NODES: none.

## Environment
`sage -python` (Sage 10.9, mpmath 40 digits). Script `compute/sage/band_sweep/band_sweep.py` (generalised in 7b562e9).

## Commands (from the repository root)
    R=compute/receipts/2026-10-30_rung_x2
    for x in 150/100 180/100 199/100: sage -python compute/sage/band_sweep/band_sweep.py $R/data/x${x/\//_}_deg40.json 40 8,10,12,15,20 $x 20
    sage -python compute/sage/band_sweep/band_sweep.py $R/data/x199_100_deg80.json 80 8,10,12,15,20 199/100 20

Wall clock: 20:57:28 – 20:57:49 EDT (cap 30 min). Nothing was shrunk.
