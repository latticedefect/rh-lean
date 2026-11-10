# leeyang_tied_scale — run

## Proposal
Registered in `proposal.md` (commit df10a293) before any computation. NODES: RH_ConnectRuelle_rh_of_leeYang_ising_diagonal,
RH_ConnectRuelle_rh_of_xiIsLeeYangLimit (context only; no statement edited).

## Run
- command: `sage -python compute/sage/leeyang_tied_scale/leeyang_tied_scale.py 7` (Sage's Python 3.14.3, numpy, scipy, mpmath 1.4.1;
  macOS arm64), repo commit 1657f27291957a0e2d0f5b8d317945d060148696 at the write-up, df10a293 at the start.
- **Stopped** at 1 h 35 min during `M = 7` (first scale), on Tom's word ("can you stop it and just see what its done"). The generator
  ran its 12 starts serially on one core with a finite-difference Jacobian; `M = 7` (14 sites, 91 couplings, 16,384 subsets per
  evaluation) had not finished its first scale. The generator writes RUN.md and RESULTS.md only at the end, so these two files are
  written by hand from `log.txt`, which has every completed row; `data/rows.json` is those rows.
- Completed: the solver control and `M = 1 … 6` at all three registered scales (18 rows).
