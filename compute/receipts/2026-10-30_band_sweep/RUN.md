# band_sweep -- 2026-10-30

## Proposal
- QUESTION: Tom, 2026-10-30 ("okay do it and get back"): can the band base's `hM` (the 45×45 pencil at `x₀ = 2.99`) be
  replaced by a smaller one with a lower cutoff `T` (and block size `J`), with a margin a Lean certificate can carry?
- HYPOTHESIS: registered in proposal.md before any computation (commit 16b40c3): POS if feasible with `J ≤ 25` and entry
  tolerance `≥ 1e−6`; NEG if nothing feasible below `T = 45`.
- NODES: none (no statement edited; the base's statements are not yet frozen).

Files: proposal.md (16b40c3), RESULTS.md (verdict first), tables.md (generated), data/ (sweep_deg40.json, sweep_deg80.json, logs).

## Environment
`sage -python` (Sage 10.9, mpmath, 40 digits). Script `compute/sage/band_sweep/band_sweep.py` (d61fd69).

## Commands (from the repository root)
    R=compute/receipts/2026-10-30_band_sweep
    timeout 3000 sage -python compute/sage/band_sweep/band_sweep.py $R/data/sweep_deg40.json 40 > $R/data/run_deg40.log
    timeout 3000 sage -python compute/sage/band_sweep/band_sweep.py $R/data/sweep_deg80.json 80 > $R/data/run_deg80.log

Wall clock: 20:49 – 20:51 EDT (cap 60 min); 36 s (degree 40), ≈ 65 s (degree 80). Timing probe at T = 18 before the run
(scratch output, not kept). Nothing was shrunk.
