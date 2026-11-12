# breathing_ladder — run

- QUESTION: as the level moves along the ladder (rung 1 ζ to x = 4, rung 2 ℚ(i) to x = 12), do the low eigenvectors of the photon-free Weil form exchange character at near crossings, and are ζ's zeros locked on rung 2 as on rung 1?
- NODES: none (context: intake `RH.ConnesVSQuad.rh_of_toeplitz_kernels`, `riemannHypothesis_of_weil_ground_states`; sealed `RH.Plans.DLadder.Low.d2_lines_of_grh`)

## Proposal
Registered in `proposal.md` (commit 6398b15f) before any computation; script `compute/sage/breathing_ladder/breathing_ladder.py`
committed in 52e85420 before its run.

## Environment
`sage -python` (Python 3.14.3, numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1; macOS-26.5.1-arm64). 14 worker processes.

## Commands (repository root; C = .lake/breathing/cache64.json, built by `widen_budget.py polys 64` in 304 s, not in git,
sha256 0dce3173157d682a7ad5e147c9e459a9b93a9b815836835684bc0989b1ba50f6)
    sage -python compute/sage/breathing_ladder/breathing_ladder.py zeros data/zeros.json
    sage -python compute/sage/breathing_ladder/breathing_ladder.py run C data/ladder.jsonl 48 60 300 2 <x = 2.000, 2.025, …, 12.000>
    sage -python compute/sage/breathing_ladder/breathing_ladder.py run C data/ladder.jsonl 48 60 300 1 <x = 1.5000, 1.5125, …, 4.0000>
    sage -python compute/sage/breathing_ladder/breathing_ladder.py run C data/conv.jsonl 64 60 300 2 2.500,5.000,8.000,12.000
    sage -python compute/sage/breathing_ladder/breathing_ladder.py run C data/conv.jsonl 64 60 300 1 2.0000,3.0000,4.0000
    sage -python compute/sage/breathing_ladder/breathing_ladder.py run C data/repro.jsonl 48 60 300 2 11.500,9.250,6.000,4.025,2.250
    sage -python compute/sage/breathing_ladder/breathing_ladder.py run C data/repro.jsonl 48 60 300 1 3.9000,3.1250,2.5000,1.8000,1.5125
    sage -python compute/sage/breathing_ladder/breathing_ladder.py analyze data/ladder.jsonl data/zeros.json data/conv.jsonl data/repro.jsonl .

Smoke test before the run (after the proposal commit; `.lake/breathing/`, not kept): `polys 12`, `zeros`, `run … 10 30 60 2
3,4,5,6,7.5` (reproduced the ladder's `λ^K(3), λ^K(4)` to 4 digits at `J = 10`).

## Files
`data/zeros.json` (6 ζ zeros and 14 `L(s, χ₋₄)` zeros below 40), `data/ladder.jsonl` (602 rows: rung 2 at 401 levels, rung 1 at
201; per row the lowest four photon-free eigenvalues to 40 digits, their eigenvectors and the zeros of their transforms on
`(0, 40]`), `data/conv.jsonl` (7 rows at `J = 64`), `data/repro.jsonl` (10 rows, second pass), `data/analysis.json`,
`data/run.log`.

Wall clock (EST): Thu Nov 12 12:51:42 EST 2026 – Thu Nov 12 12:58:23 EST 2026.
