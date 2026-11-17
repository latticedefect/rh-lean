# letter_envelope_reach — run

- QUESTION: at the stored rung-1 levels x = 1.5 … 4 of `door_ground_states`, up to what height on the lines σ = 0.55, 0.6, 0.75, 0.9 does the pointwise door's inequality `‖F − S‖ < ‖F‖` hold, with `F` the ground state's centred transform times `⟨K_x, θ_x⟩` and `S = ζ(s)·M_λ(s)` the transform of the whole `ℰ(h_λ)`, when the true difference is used in place of its `L²` bound: is the mismatch a factor or an additive error?
- NODES: none (context: intake `RH.Letter.zeta_ne_zero_of_close_at`, `RH.Letter.zeta_ne_zero_of_level_close`, `intake/raw/plans_2026-11-16/thesis_holonomy/LetterConvergence.lean`)

## Proposal
Registered in `proposal.md` (commit d037f4b09) before any computation; amendment 1 (control C2's method, the detail levels) and
the script `compute/sage/letter_envelope_reach/letter_envelope_reach.py` committed in 15901272e before any computation. A smoke
test at the single level `x = 3.0000` was written to `.lake/letter/env_smoke.jsonl` and `.lake/letter/env_smoke_detail.json` (not
kept) after that commit and before the run; its numbers (no break to height 30 on the four lines, `L²` bound's reach 20) were seen
before the run; the script was not changed after it (sha256 `c033eb05…2961f`).

## Environment
`sage -python` (Python 3.14.3, mpmath 1.4.1; macOS-26.5.1-arm64). 12 worker processes. The generator's commit is 15901272e;
HEAD when the run started at 19:39:23 EST was efb79207a (another session's commit; it does not touch the script or its input).

## Commands (repository root; R = this folder; S = the script)

    sage -python S controls R/data/controls.json
    sage -python S run R/data/levels.jsonl R/data/detail.json all
    sage -python S analyze R/data/levels.jsonl R/data/controls.json R

`log.txt` holds the output of all three (controls from 19:39:23, the 201 levels in 201 s finishing 19:46:32, analyze 19:50 EST).
Input: `compute/receipts/2026-11-12_door_ground_states/data/ladder.jsonl`, sha256
`27ab31ff09c767e943df8524cdf93aecac710368b9bb93b522e514af37aa065c`; for control C5 the same receipt's `data/conv.jsonl`; for
control C4 `compute/receipts/2026-11-16_letter_trial_distance/data/levels.jsonl`.

## Parameters
As `letter_trial_distance` (`DPS = 50`, `NP = 120`, `NQ = 100`, `NQ_THETA = 200`); `σ ∈ {0.55, 0.6, 0.75, 0.9}`,
`τ = 0, 0.25, …, 30` (121 heights); thresholds 1, ½, 0.1; resolved floor `10⁻¹²` of the line's largest `|F|`; control C2 at 150
digits.

## Files
`data/levels.jsonl` (201 rows: `r` and `log10 |F|/max|F|` at every grid point of the four lines, the reaches, the `L²` bound's
reach, the first break, `max |ε|`, `max |tail|/|S|`; sha256 `2e743b2f…ef6af`), `data/detail.json` (`ε` and `|ζ|` at every grid
point for `x = 2, 2.5, 3, 3.5, 4`), `data/controls.json`, `data/summary.json` (the verdict and its inputs, written by `analyze`),
`RESULTS.md` (written by `analyze`; its last section, marked post hoc, was added by hand from `data/levels.jsonl` after the
verdict), `log.txt`.

## Filing
At Tom's word ("DON'T file and commit when you are done.. as we have another agent sealing") the receipt was held uncommitted
after the run; it was filed (`compute/INDEX.md`, the `thesis_holonomy` row of `dag/STATE.md`, the route's notes §3.8) and
committed the same evening at his word "Sealing done, file it".
