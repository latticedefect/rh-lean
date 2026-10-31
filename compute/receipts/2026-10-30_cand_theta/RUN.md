# cand_theta -- 2026-10-30

## Proposal
- QUESTION: Tom ("definite double", no zeros): is there a lattice/arithmetic map V with W_x(g) = ‖V g‖² for Weil's window form at x = 2.99, 7.39, 20.09 — E8 theta samples (T1), Brandt-vector Hecke translates at q = 167, 1009 (T2) — against a random trace-matched PD control (T3)?
- HYPOTHESIS: registered in proposal.md (commit a99780f) before any computation: all three NEG; POS only if residual < 1e-2 at all levels and ground-state zeros within 0.1 of γ₁, γ₂.
- NODES: none.

## Environment
`sage -python` (Sage 10.9; numpy, scipy, Sage `BrandtModule`). Scripts in `compute/sage/cand_theta/`: `ct_brandt.py` (Brandt matrices
T_1..T_20 and the self-adjointness test, exact integers), `cand_theta.py` (harness copied from `compute/sage/ground_state/edge_scan.py`
at λ = 1, J = 14; candidates; measures), `ct_show.py` (prints data/cand_theta.json).

## Commands (from the repository root)
    sage -python compute/sage/cand_theta/ct_brandt.py 167 20 compute/receipts/2026-10-30_cand_theta/data/brandt_167.json
    sage -python compute/sage/cand_theta/ct_brandt.py 1009 20 compute/receipts/2026-10-30_cand_theta/data/brandt_1009.json
    sage -python compute/sage/cand_theta/cand_theta.py compute/receipts/2026-10-30_cand_theta/data
    /usr/bin/python3 compute/sage/cand_theta/ct_show.py compute/receipts/2026-10-30_cand_theta/data

Wall clock: Brandt 1.2 s (167), 9.7 s (1009); candidates 3.5 s. Cap 60 min, used well under 5.
Deviation from the proposal text: h(1009) = 84 (cusp dimension 83), not 85 (the proposal's arithmetic slip; the run reads h from Sage).

## Files (sha256)
    264912712dee374b5330d6627635367011018157f73453d820298b3556da1387  data/brandt_1009.json
    c6d0e83359e6b9a65930cd8305ab231f6747b14463968d0236017deafd2f8577  data/brandt_167.json
    02cd47e540aa6f54da539b54ea5ab240f49e40c31b35288ce3b48959270cf58f  data/cand_theta.json
All under 2 MB and committed.
