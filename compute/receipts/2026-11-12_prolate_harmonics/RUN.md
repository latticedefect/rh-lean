# prolate_harmonics — run

- QUESTION: inside the zero-free gap, are the four lowest states of the door's form the prolate spheroidal harmonics of the window [−a, a] and the band [−γ₁, γ₁], and is γ₁ the band that fits best?
- NODES: none (context: intake `RH.ConnesVSQuad.Wire.riemannHypothesis_of_weil_ground_states`; open `RH.Thesis.CC.Skel.sonin_trace_identity`, `eps_form_bound`)

## Proposal
Registered in `proposal.md` (commit 8ea9009d) before any computation; script `compute/sage/prolate_harmonics/prolate_harmonics.py`
committed before its run. Smoke test, after the registration and before the full run, on 8 of the stored levels (`.lake/prolate/`,
not kept): every control passed and the subset already showed the best band above `γ₁` (1.26 at `ζ` level 4, 1.36 at `ℚ(i)` level
20). Nothing in the proposal or the script changed after it.

## Environment
`sage -python` (Python 3.14.3, numpy 2.4.4, scipy 1.17.1; macOS-26.5.1-arm64). 14 worker processes. Float64 throughout.

## Data (read only)
`compute/receipts/2026-11-12_door_ground_states/data/ladder.jsonl` (562 rows, `J = 64`) and `conv.jsonl` (7 rows, `J = 80`).

## Commands (repository root; R = this folder; D = door_ground_states' data folder; S = the script)
    sage -python S run D/ladder.jsonl D/conv.jsonl R/data/prolate.json
    sage -python S analyze R/data/prolate.json R

## Files
`data/prolate.json` (569 rows: per level the parity order, the four energies, `ρ₀ … ρ₃`, the band scans for `n = 0, 1, 2`, the node
band, `1 − λ_n`, the control values), `data/analysis.json`, `data/run.log`; `RESULTS.md` written by the analyze stage.

Wall clock (EST): Thu Nov 12 18:00:50 – 18:02:33.
