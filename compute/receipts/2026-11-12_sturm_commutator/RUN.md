# sturm_commutator — run

- QUESTION: does the door's Weil form (both parity sectors, ζ and ℚ(i), J = 64) nearly commute with a prolate operator P_c = −d/dw((a² − w²) d/dw) + (c/a)² w² on [−a, a], c fitted per level, compared with a spectrum-kept random matrix and with the same form with its prime comb scrambled; and do its low eigenvectors coincide with P_c's at one c?
- NODES: none (context: intake `RH.ConnesVSQuad.Wire.riemannHypothesis_of_weil_ground_states`; sealed `RH.Thesis.CC.Prolate.prolateOp`, `prolateOp_sym_interval`, `fourier_prolateOp`; open `RH.Thesis.CC.Skel.sonin_trace_identity`)

## Proposal
Registered in `proposal.md` (commit 5963df33) before any computation; amended in c6953f62 (the gain criterion, Part G) after a
smoke test of the `checks` stage alone (controls C3, C4: the band-limiting operator and `pro_cv`, no door form computed), as the
amendment says. Script `compute/sage/sturm_commutator/sturm_commutator.py` committed in 4d5e3a05 before its run; smoke test after
the amendment and before that commit at `J = 20` on rung 2 `x = 3, 10` (`.lake/sturm/`, not kept; it uses the `J = 64` caches
truncated). Nothing in the proposal or the script changed after the smoke test.

## Environment
`sage -python` (Python 3.14.3, numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1; macOS-26.5.1-arm64). 4 worker processes (the machine was
shared with other runs, load ≈ 15).

## Commands (repository root; R = this folder; S = the script; D = `compute/receipts/2026-11-12_door_ground_states/data/ladder.jsonl`;
caches `.lake/breathing/cache64.json` sha256 0dce3173…ba50f6, `.lake/door/cache_odd64.json` d19e2461…94aed6,
`.lake/breathing/cache80.json` d99f1a17…6f891, `.lake/door/cache_odd80.json` d4fb4760…1d43a6 (the files `door_ground_states` used;
none in git))

    sage -python S checks R/data/checks.json
    sage -python S run .lake/breathing/cache64.json .lake/door/cache_odd64.json D R/data/ladder.jsonl 64 70 360 2 <x = 2.000, 2.250, …, 20.000>
    sage -python S run .lake/breathing/cache64.json .lake/door/cache_odd64.json D R/data/ladder.jsonl 64 70 360 1 <x = 1.5000, 1.5625, …, 4.0000>
    sage -python S run .lake/breathing/cache80.json .lake/door/cache_odd80.json D R/data/conv.jsonl 80 70 360 1 2.0000,3.0000,4.0000
    sage -python S run .lake/breathing/cache80.json .lake/door/cache_odd80.json D R/data/conv.jsonl 80 70 360 2 5.000,10.000,15.000,20.000
    sage -python S analyze R/data/ladder.jsonl R/data/conv.jsonl R/data/checks.json \
        compute/receipts/2026-11-12_prolate_harmonics/data/prolate.json R

## Files
`data/ladder.jsonl` (114 rows, `J = 64`: per level each sector's four lowest eigenvalues (40 digits), the C1 differences, and for
`F`, `A`, the three `S` draws and the four `R` draws: `c*`, per-sector minimisers, `ρ₈`, `ρ₁₆`, `ρ₆₃`, `ρ₁₆` at `c = 0`; for `F` also
`ρ₁₆` on `c = 0, 0.5, …, 40`, at `aγ₁`, and the overlaps at `c_o*`, `c*`, `aγ₁`), `data/conv.jsonl` (7 rows, `J = 80`),
`data/checks.json` (C3, C4), `data/analysis.json`, `data/run.log`; `RESULTS.md` written by the analyze stage (the closing summary
added by hand after it).

Wall clock (EST): Thu Nov 12 20:13:29 – 20:55:34 (checks and rung 2 to 20:51:05, rung 1 to 20:53:59, `J = 80` to 20:55:33).
