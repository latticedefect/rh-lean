# zero_side_minima — run (stopped before completion, 2026-11-17)

- QUESTION: from the zeros alone (zeros 1–3000 summed exactly, the smooth Riemann–von Mangoldt density above them), at the integer levels 3 … 12 in widen_budget's basis (J = 60 … 160, 150 digits): does the zero side reproduce the photon-free minima λ(x), which zeros carry them, is photon_lock's ratio q the limit 0.6412 fixed by Ξ's moments rather than 16/25, and does a law in Riemann's Φ(½ log x)⁴ predict x = 11, 12? (hint H104) Stopped before completion on Tom's word ("not just test this in lean this s not what you were suppsoed to do"): no results.
- NODES: none edited. Context: RH_Stitch_TransferStep_widen_core_ge_three (open); the identity read here is sealed as RH.EFBridge.weilForm_eq_onLine_add_offLine, RH.EFBridge.riemannHypothesis_iff_offLine_zero

## Proposal
`proposal.md`, committed in 5f0817713 with the generator `compute/sage/zero_side_minima/zero_side_minima.py`, before the run.

## Commands (repository root; `G` the generator, `C` = `.lake/grassmann_banach/wb_cache80.json`, sha256 in `data/cache_sha256.txt`)
    sage -python $G zeros 3001 data/zeros.json                                                  # completed, 165 s
    sage -python $G ctl data/zeros.json data/ctl.json                                           # completed
    sage -python $G run zero 12,11,10,9,8,7,6,5,4,3 160 150 1500,3000 data/zeros.json $C data/zero_J160.jsonl   # stopped
    (not started: the J = 100, 120 zero side; the J = 60, 80 prime side; the report)

## What is in `data/`
`zeros.json` (3001 zeros, 45 digits), `ctl.json` (controls C4, C6 and Ξ's moments, as the generator computed them), and the rows of
`zero_J160.jsonl` written before the stop. None of it is evaluated against the proposal's rules; the hypotheses were not decided.
The quick tests the proposal discloses are in `intake/raw/plans_2026-11-17/zero_side_minima/` (`NOTES.md`).
