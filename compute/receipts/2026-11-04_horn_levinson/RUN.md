# horn_levinson -- RUN (2026-11-04)

## Proposal
- QUESTION: Tom ("gabriels horn buddy..", "Levinson check first"; H96 on H95, Witten arXiv:2611.05051): in the dissolving (2,3,n) ladder, is PSL2(Z)'s threshold (zero-mode) constant c0 = (1/4)(1 - phi(1/2)) = 1/2 a constant of the cusp, visible state by state as F_0(r_k) = k down to the first rung at every n, or carried by the ladder's slide to threshold?
- HYPOTHESIS: registered in `proposal.md`, committed as ca5c4644 on `exp/horn-levinson` (2026-11-04 21:17 EST) before any computation, with criteria L0-L4 and the verdict rule; the author's prior exposure (horn_dissolve's RESULTS.md, a mental first-rung estimate) is disclosed there.
- NODES: none.

## Run
Interpreter `/usr/local/bin/sage -python` (Sage 10.9; numpy, scipy, float64). Branch `exp/horn-levinson` from main 7865a33b.
Inputs, read-only: `compute/receipts/2026-11-03_horn_dissolve/` (`eigenvalues.json`, `maass_psl2z.json`, `criteria.json`,
`data/smooth_tables.npz`, `data/hej_*.json`), and `compute/sage/horn_dissolve/smooth.py` (`K_n`, imported).
Code, written for this receipt and read end to end: `compute/sage/horn_levinson/horn_levinson.py` (registered computation),
`compute/sage/horn_levinson/posthoc_maass.py` (post hoc, written after the run, section 6 of RESULTS.md).

## Commands (repository root)
    R=compute/receipts/2026-11-04_horn_levinson; S=compute/receipts/2026-11-03_horn_dissolve
    sage -python compute/sage/horn_levinson/horn_levinson.py $S $R > $R/tables.md      # 21:18:46-21:18:49 EST; writes levinson.json
    sage -python compute/sage/horn_levinson/posthoc_maass.py $S $R > $R/posthoc.md      # 21:22, post hoc

## Deviations and disclosures
1. The registered script was run once; one cosmetic edit before that run (two print lines rewritten without `chr()` codes). No
   threshold, rule or definition was changed after the proposal commit.
2. Post hoc (not registered): the extra state near r = 24.12 at every n, its identification with the even Maass form r = 24.11235
   (present in two of horn_dissolve's three Hejhal parameter sets, rejected by its consensus rule), and the recomputation of
   horn_dissolve's S_inf means and RMS D_n with that form restored. The finite-n deficit law (n^2 x deficit ~ 1.1e3) is also post hoc.
3. The registered verdict uses r <= 24 and is unaffected by the missing form (24.11 > 24).

## Timing
Proposal 21:17; registered run 3 s; post hoc 21:22; receipt written by 21:30 EST.
