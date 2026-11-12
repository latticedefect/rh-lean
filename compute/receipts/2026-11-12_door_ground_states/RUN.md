# door_ground_states — run

- QUESTION: on the Connes–van Suijlekom door's own form (pole term included), both parity sectors, ζ and ℚ(i): does the ground state's margin follow the sliding zero (λ₁ ≈ C (z₁ − γ₁), z₁ above γ₁ and not increasing), and are the door's H2 (a gap above the ground state) and H3 (an even ground state) true at every computed level of ζ?
- NODES: none (context: intake `RH.ConnesVSQuad.Wire.riemannHypothesis_of_weil_ground_states`; sealed `RH.Thesis.weilForm`, `RH.LevelThree.Band.Wire.weilForm_nonneg_of_le_seven_halves`)

## Proposal
Registered in `proposal.md` (commit 4d5e9ed4) before any computation; script `compute/sage/door_ground_states/door_ground_states.py`
committed in 861d57d9 before its run (smoke test at `J = 10` in `.lake/door/`, not kept).

## Environment
`sage -python` (Python 3.14.3, numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1; macOS-26.5.1-arm64). 14 worker processes.

## Commands (repository root; R = this folder; S = the script; CE64 = `.lake/breathing/cache64.json`, sha256
0dce3173157d682a7ad5e147c9e459a9b93a9b815836835684bc0989b1ba50f6; CE80 = `.lake/breathing/cache80.json`, sha256
d99f1a1782c5a5f0d55a7f6d109704aeee7cd666f98d85b3bdf4eef683f6e891; CO64, CO80 = `.lake/door/cache_odd64.json`, `cache_odd80.json`,
built here, sha256 d19e2461f10839bb2253664ab8084e482d20b01634e7e14541136df8cb94aed6 and
d4fb47606463fe6bec8da0af69c3b01a9a392cdca1b477005e31bcb32b1d43a6; none in git)

    sage -python S polys_odd 64 CO64
    sage -python S run CE64 CO64 R/data/ladder.jsonl 64 70 360 1 <x = 1.5000, 1.5125, …, 4.0000>
    sage -python S run CE64 CO64 R/data/ladder.jsonl 64 70 360 2 <x = 2.000, 2.050, …, 20.000>
    sage -python S run CE64 CO64 R/data/repro.jsonl 64 70 360 1 3.9000,3.0000,2.5000,1.7500
    sage -python S run CE64 CO64 R/data/repro.jsonl 64 70 360 2 19.000,12.500,7.000,3.000
    sage -python S polys_odd 80 CO80
    sage -python S run CE80 CO80 R/data/conv.jsonl 80 70 360 1 2.0000,3.0000,4.0000
    sage -python S run CE80 CO80 R/data/conv.jsonl 80 70 360 2 5.000,10.000,15.000,20.000
    sage -python S analyze R/data/ladder.jsonl R/data/conv.jsonl R/data/repro.jsonl \
        compute/receipts/2026-11-12_breathing_ladder_2/data/ladder.jsonl compute/receipts/2026-11-12_breathing_ladder_2/data/zeros.json R

**Interruption.** The machine was restarted during the rung-2 stage, after 229 complete rows (rung 1: all 201; rung 2: 28). Every
stored row parsed as complete JSON. The run was resumed with the rung-2 stage on the 333 levels not yet computed (appended to the
same `ladder.jsonl`), then the remaining stages as listed. The rows are deterministic; C8 (the reverse-order rerun of four levels per
rung; five of the eight, all of rung 1's and rung 2's `x = 3`, first computed before the interruption) agrees to 0.

## Files
`data/ladder.jsonl` (562 rows: rung 1 at 201 levels, rung 2 at 361; per row, each sector's four lowest eigenvalues to 40 digits,
eigenvectors, transform zeros on `(0, 40]`, and the photon-free even eigenvalues), `data/repro.jsonl` (8 rows), `data/conv.jsonl`
(7 rows at `J = 80`), `data/analysis.json`, `data/run.log`; `RESULTS.md` written by the analyze stage.

Wall clock (EST): Thu Nov 12 16:39:32 – about 16:53 (odd cache `J = 64`, rung 1, rung 2 to 28 levels), interrupted; 16:58:49 –
17:35:14 (the rest).
