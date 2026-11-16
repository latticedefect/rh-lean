# letter_trial_distance — run

- QUESTION: at the stored rung-1 levels x = 1.5 … 4 of `door_ground_states`, how far in L² is the trial function of Connes's letter (ℰ of the vanishing-integral combination of the first and third even prolate functions of [−√x, √x]) from the ground state of the door's form, does the door's quantity D = d·√(√x log x) fall, and do the trial function's transforms approach ξ on 93 points of the half strip (Fact 6.4)?
- NODES: none (context: intake `RH.Letter.riemannHypothesis_of_gap_and_trial`, `intake/raw/plans_2026-11-16/thesis_holonomy/LetterConvergence.lean`; sealed `RH.ConnesVS.theorem_6_1`, `RH.Hurwitz.hurwitz_ne_zero`)

## Proposal
Registered in `proposal.md` (commit ab4dda0a1) before any computation; amendment 1 (quadrature node counts) and the script
`compute/sage/letter_trial_distance/letter_trial_distance.py` committed in d743113a7 before any computation. A smoke test at the
single level `x = 3.0000` was written to `.lake/letter/smoke.jsonl` (not kept) after that commit and before the run; the script was
not changed after it.

## Environment
`sage -python` (SageMath 10.9; Python 3.14.3, mpmath 1.4.1; macOS-26.5.1-arm64). 12 worker processes. Repository at the run:
d743113a7 (the generator's commit; HEAD when the run started at 17:54:30).

## Commands (repository root; R = this folder; S = the script)

    sage -python S controls R/data/controls.json
    sage -python S run R/data/levels.jsonl all
    sage -python S analyze R/data/levels.jsonl R/data/controls.json R

`log.txt` holds the output of the first two (started 17:54:30, finished 17:57:28 EST, 124 s for the 201 levels). Input:
`compute/receipts/2026-11-12_door_ground_states/data/ladder.jsonl`, sha256
`27ab31ff09c767e943df8524cdf93aecac710368b9bb93b522e514af37aa065c`.

## Parameters
`DPS = 50`, `NP = 120` (60 even Legendre functions; control 160), `NQ = 100` nodes per piece (control 140), `NQ_THETA = 200`,
`σ ∈ {0.6, 0.75, 0.9}`, `τ = 0 … 30`, slopes over the 161 levels with `2 ≤ x ≤ 4`.

## Files
`data/levels.jsonl` (201 rows), `data/controls.json`, `data/summary.json` (the verdict and its inputs, written by `analyze`),
`data/posthoc.json` (computed after the verdict, outside it; see `RESULTS.md`), `RESULTS.md`, `log.txt`.
