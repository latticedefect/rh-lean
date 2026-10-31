# cand_sos -- 2026-10-30

## Proposal
- QUESTION: Tom's brief: is Weil's window form `W_x` a non-negative combination of explicit PSD arithmetic atoms (pole square, Lévy atoms, prime atoms, mixed translate atoms)? Brute-force NNLS in the window basis; DH control at `a = 2`.
- HYPOTHESIS: registered in proposal.md (commit 789ad48) before any computation; expectation NEG.
- NODES: none.

## Environment
`sage -python` (Sage 10.9: numpy 2.4.4, scipy 1.17.1, float64). Script `compute/sage/cand_sos/cand_sos.py` (harness code copied from `compute/sage/ground_state/edge_scan.py` and `dh_window.py`, unedited originals). Branch `exp/cand-sos` from `main` (d01c546).

## Commands (from the repository root)
    sh compute/sage/cand_sos/run_all.sh
which runs `sage -python compute/sage/cand_sos/cand_sos.py <Z|DH> <a> <J> data/<func>_a<a>_J<J>.json` for
Z (0.5476366937, 20), (0.5476366937, 56), (1, 20), (1, 70), (1.5, 20), (1.5, 85), (2, 100) and DH (2, 100), (2, 20), (1.5, 85)
(5 in parallel, two waves). Wall clock 22:34:17 – 22:34:39 EDT (1.7 – 14.9 s each; cap 60 min). One probe run of Z a = 1, J = 20
immediately before (same script, same output file, overwritten by the registered run): no change to the script between probe and run.
Cross-check (scratch, `lsq_linear` BVLS on Z a = 1.5, J = 85, same matrices): same optimum `0.421250`.

## Files
`data/*.json` (10 runs, a few KB each), `data/run.log`, `proposal.md`, `RESULTS.md`. Nothing over 2 MB.
