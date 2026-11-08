# level_three_block — run

## Proposal
- QUESTION: is a two-block certificate for PFLevel 3 (widen_core at n = 2) numerically feasible at a Lean-checkable size: some N ≤ 40 with coupling γ(N) ≤ μ_F(N)/2, the Fourier complement bound?
- HYPOTHESIS: registered in `proposal.md` (commit f5026907) before any computation: some N ≤ 40 passes for its best registered κ, γ converged in J' (60 vs 80, ≤ 10 %), the prime-weight × 1.01 control passing at no N.
- NODES: RH_Stitch_TransferStep_widen_core, RH_Stitch_TransferStep_widen_core_iff, RH_Hammer_WidenTwo_weilForm_two_fourier, RH_ArchEnclosure_archKernel_mono (context only; no statement edited)

## Environment
`sage -python`: Python 3.14.3, numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1; macOS-26.5.1-arm64. Repository commit at the run: f5026907.

## Commands (from the repository root; S = the session scratchpad)
    sage -python compute/sage/widen_budget/widen_budget.py polys 80 $S/wb_cache80.json                      # 1141 s, data/polys80.log
    sage -python compute/sage/level_three_block/level_three_block.py mats $S/wb_cache80.json 100 1 data/mats_zeta_dps100.json
    sage -python compute/sage/level_three_block/level_three_block.py mats $S/wb_cache80.json 100 101/100 data/mats_control_dps100.json
    sage -python compute/sage/level_three_block/level_three_block.py mats $S/wb_cache80.json 150 1 data/mats_zeta_dps150.json
    sage -python compute/sage/level_three_block/level_three_block.py analyse data/mats_<tag>.json data/an_<tag>.json   # three tags
    sage -python compute/sage/level_three_block/level_three_block.py report data/an_zeta_dps100.json data/an_control_dps100.json data/an_zeta_dps150.json data/tables.md

## Files
`data/polys80.log` (cache build, hashes), `data/mats.log`, `data/analyse.log`, `data/mats_*.json` (the 80 × 80 matrices `B` and
pole vectors `b` in orthonormal coordinates, 45 digits), `data/an_*.json` (every row), `data/tables.md` (the report).
The cache `wb_cache80.json` (47 MB) is not in git. Its sha256 `e2b7d46e…f379` differs from the one recorded on 2026-11-01
(`1606f386…bf4b`): the polys stage writes pairs in completion order (`imap_unordered`; first keys here `74,78`, `73,79`, `76,77`),
so the bytes are not reproducible. Key-sorted sha256 recorded for future runs: `bcb899cc…3599`. Content check: the constrained
level-3 minimum on V_80 reproduces `widen_budget` (9.451034e−4 against 9.451e−4; control −5.440849e−4 against −5.4e−4).

Wall clock (EST): proposal committed 08:48:30 (f5026907); polys 08:49:27 – 09:08:29; mats 09:09:37 – 09:09:43; analyse 09:10:39 – 09:10:43.
