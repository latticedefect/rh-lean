# cand_connes -- 2026-10-30

## Proposal
- QUESTION: Tom: is Connes's semilocal construction (adele class space truncated to S = {∞} ∪ {p < x}, cutoff Λ, Sonin compression) a zero-free "definite double" `W_x(g) = ‖V_x g‖²` on the window basis, at x = 2.99, 7.39, 20.09?
- HYPOTHESIS: registered in proposal.md (commit 2ef6b36) before any computation; amendment (basis change, predictions unchanged) commit 6f570a0 before any level run. The amendment's header says "23:0x"; it was written and committed at 22:53 EDT.
- NODES: none (no Lean statement written: the verdict is not POS). `zeta_ne_zero_of_definite_double` does not exist in this repository (grep over the tree finds no occurrence).

## Environment
`sage -python` (Sage 10.9: numpy, scipy float64). Script `compute/sage/cand_connes/cand_connes.py`. Its window-form block
is copied from `compute/sage/ground_state/edge_scan.py`.
Background reading: Connes–Consani arXiv:2006.13771 (pages 1–7 read, for Thm 1, Thm 3 and (5)); Connes 1999 is cited
from memory for the semilocal set-up.

## Commands (from the repository root)
    sage -python compute/sage/cand_connes/cand_connes.py check data/check.json            # V0, V1, V2, V2b
    sage -python compute/sage/cand_connes/cand_connes.py level 0.5476366937 data/level_a0.5476366937.json
    sage -python compute/sage/cand_connes/cand_connes.py level 1.0 data/level_a1.0.json
    sage -python compute/sage/cand_connes/cand_connes.py level 1.5 data/level_a1.5.json
    # convergence tests at x = 7.39, log Λ = 0
    sage -python compute/sage/cand_connes/cand_connes.py level 1.0 data/level_a1.0_T3000_L0.json 3000 0.0
    sage -python compute/sage/cand_connes/cand_connes.py level 1.0 data/level_a1.0_R64_L0.json 1200 0.0 64 112
(`data/` = `compute/receipts/2026-10-30_cand_connes/data/`. The three level runs were started in parallel.)

`data/pass1_divided/` is an earlier launch of the same level runs. It was stopped at 22:56 while a different formula for
the leakage term was being tried. That formula ("pass 2", `sonin_density_hat2`) failed check V2b (its E differs from the
Legendre result by 0.8 at S = {∞}) and is not used. The final level runs (22:57 onward) use pass 1, the same formula as
`pass1_divided`, which reproduces its numbers.

Wall clock: proposal 22:43; checks 22:45–23:00; level runs 22:53–23:08 EDT (see `data/wallclock.txt` and the logs).
Cap 90 min. Nothing was shrunk.
