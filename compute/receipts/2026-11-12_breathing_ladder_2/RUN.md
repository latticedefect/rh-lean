# breathing_ladder_2 — run

- QUESTION: on rung 2 (ℚ(i)) at J = 64 to x = 20, do avoided crossings hand locked zeros between ranks, does every ζ zero below 26 hold a persistent lock, does the ground state's margin fall faster across the split prime 13; and are the Brandt Hecke angles at p ≤ 13 nearer the p-adic Plancherel measure than Sato–Tate?
- NODES: none (context: intake `RH.ConnesVSQuad.rh_of_toeplitz_kernels`, `riemannHypothesis_of_weil_ground_states`; sealed `RH.Plans.DLadder.Low.d2_lines_of_grh`)

## Proposal
Registered in `proposal.md` (commit 58a4fc34) before any computation; script `compute/sage/breathing_ladder/breathing_ladder2.py`
committed in 4794086e before its run. Part A's rows come from `breathing_ladder.py run`, unchanged since 52e85420.

## Environment
`sage -python` (Python 3.14.3, numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1; macOS-26.5.1-arm64). 14 worker processes for the ladder,
4 for the Brandt stage.

## Commands (repository root; R = this folder; S = `compute/sage/breathing_ladder/breathing_ladder.py`, S2 = `breathing_ladder2.py`)
Caches (not in git): C64 = `.lake/breathing/cache64.json` (from the first run, sha256
0dce3173157d682a7ad5e147c9e459a9b93a9b815836835684bc0989b1ba50f6); C80 = `.lake/breathing/cache80.json`, built by
`sage -python compute/sage/widen_budget/widen_budget.py polys 80 .lake/breathing/cache80.json` in 1360 s, sha256
d99f1a1782c5a5f0d55a7f6d109704aeee7cd666f98d85b3bdf4eef683f6e891.

    sage -python S zeros R/data/zeros.json
    sage -python S run C64 R/data/ladder.jsonl 64 70 360 2 <x = 2.000, 2.025, …, 20.000>
    sage -python S run C64 R/data/ladder.jsonl 64 70 360 1 <x = 1.5000, 1.5125, …, 4.0000>
    sage -python S run C64 R/data/repro.jsonl 64 70 360 2 19.500,15.250,11.000,6.000,2.250
    sage -python S run C64 R/data/repro.jsonl 64 70 360 1 3.9000,3.1250,2.5000,1.8000,1.5125
    sage -python S2 brandt R/data/brandt.json
    sage -python S run C80 R/data/conv.jsonl 80 70 360 2 5.000,10.000,15.000,20.000
    sage -python S run C80 R/data/conv.jsonl 80 70 360 1 2.0000,3.0000,4.0000
    sage -python S2 analyze R/data/ladder.jsonl R/data/zeros.json R/data/conv.jsonl R/data/repro.jsonl R/data/brandt.json R

## Files
`data/zeros.json` (6 ζ zeros, 14 `L(s, χ₋₄)` zeros below 40), `data/ladder.jsonl` (922 rows: rung 2 at 721 levels, rung 1 at 201;
per row the lowest four photon-free eigenvalues, their eigenvectors, their transforms' zeros on `(0, 40]`), `data/repro.jsonl`
(10 rows, second pass in reverse order), `data/conv.jsonl` (7 rows at `J = 80`), `data/brandt.json` (eigenvalues of `T_p`,
`p = 2 … 13`, on `BrandtModule(N)`, `N = 2003, 3001, 4001, 5003`, dimensions 168, 250, 334, 418), `data/analysis.json`,
`data/run.log`; `RESULTS.md` written by the analyze stage.

Wall clock (EST): Thu Nov 12 13:29:15 – 13:50:46 (ladder, repro, Brandt), 13:51:50 – 13:52:40 (J = 80 controls, analysis).
