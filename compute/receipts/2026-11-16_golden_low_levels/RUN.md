# golden_low_levels — run

- QUESTION: at the stored rung-1 levels 2 ≤ x < 4, what is the lowest value μ(x) of the archimedean form on even windows of zero pole moment (even Legendre basis, J = 64), and is the golden margin m(x) = 2μ(x) + log 5 positive (for x < 4 the form of ℚ(√5) on such a window is twice the archimedean form plus log 5 times the square norm)?
- NODES: none (context: intake `RH.Bootstrap.GoldenChain.riemannHypothesis_of_pfLevelG_ge_three`, `pfLevelG_lt_four_iff`, `weilFormG_lt_four_plancherel`)

## Proposal
Registered in `proposal.md` (commit 4b5aa5652) before any computation; amendment 1 (the disclosure, commit 0a621d36c) and
amendment 2 (control C2's tolerance, one internal control, what the generator reuses, commit f7ed84484) before any
computation. Script `compute/sage/golden_low_levels/golden_low_levels.py` committed in f7ed84484 before its run.

Smoke test (declared in amendment 2, not kept): `J = 8`, `dps = 40`, `N = 120`, the one level `x = 2.0000`, on
`.lake/breathing/cache12.json`; it returned `μ(2) = 0.54710`, the value already known from `2026-11-01_widen_budget`.

## Environment
`sage -python` (Python 3.14.3, mpmath 1.4.1, numpy 2.4.4; macOS-26.5.1-arm64). 14 worker processes. Repository commit at
the run: f7ed84484f98843776fcb5645d7527cdfff4e0b2. Started 2026-11-17T03:59:10Z, ended 2026-11-17T04:01:58Z (local date
2026-11-16); 168 s wall, 1989 s summed over the 161 ladder rows.

## Commands (repository root; R = this folder; S = the script; CE = `.lake/breathing/cache64.json`, sha256
0dce3173157d682a7ad5e147c9e459a9b93a9b815836835684bc0989b1ba50f6, not in git, the cache `2026-11-12_door_ground_states` used)

    sage -python S run CE R/data/ladder.jsonl 64 70 360 <x = 2.0000, 2.0125, …, 4.0000>      161 rows
    sage -python S run CE R/data/conv.jsonl 48 70 360 2.5000,3.0000,3.5000,3.9875            control C3
    sage -python S run CE R/data/prec.jsonl 64 100 360 2.0000,3.0000,3.5000,3.9875           control C5
    sage -python S analyze R/data/ladder.jsonl R/data/conv.jsonl R/data/prec.jsonl R

All four ran as one shell command with stdout and stderr to `log.txt`.

## Files
- `data/ladder.jsonl` (161 rows: `x`, `a`, the two lowest eigenvalues `mu` on the subspace of zero pole moment to 40
  digits, `m`, the minimiser's coefficients in the even Legendre basis as floats, its pole moment, norm and Rayleigh
  residuals), `data/conv.jsonl` (4 rows, `J = 48`), `data/prec.jsonl` (4 rows, `dps = 100`), `data/analysis.json`
  (controls, verdict, every level's `μ`, `μ₂`, `m`).
- `RESULTS.md` (written by the analyze stage), `log.txt`.

## Notes
- Control C5 reads `|Δμ| = 0`: the eigenvalues are stored to 40 significant digits, and the `dps = 100` and `dps = 70`
  values agree in every stored digit.
- The level `x = 4.0000` is in `ladder.jsonl` and reported with no verdict (the Lean identity is for `x < 4`).
- Found afterwards (2026-11-17): this run repeats earlier ones that its disclosure did not open. `2026-11-07_golden_arch_ground` computed the archimedean minimum at levels 2, 3, 4 (`0.54703, 0.08250, −0.15433`, `J = 60`; golden margin `2.703, 1.774, 1.301`), `2026-11-07_golden_comb` the golden minimum at the integer levels 3 to 11, and `2026-11-07_golden_split` at 10 to 21 (`J = 80`). The values agree with this run's to the basis size. The three receipts have empty question fields in `compute/INDEX.md`; the search before registration did not open them.
