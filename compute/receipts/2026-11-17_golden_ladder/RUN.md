# golden_ladder — run

- QUESTION: at the levels x = 4.00, 4.05, …, 12.00, what is the lowest value μ_G(x) of the golden form (the form of ℚ(√5): twice the archimedean form plus log 5 times the square norm, minus the prime terms with weights 1 + χ₅, which are the terms at 4, 5, 9, 11) on even windows of zero pole moment (even Legendre basis, J = 64), and is it positive at every level where J = 64 and J = 80 agree?
- NODES: none (context: intake `RH.Bootstrap.GoldenChain.riemannHypothesis_of_pfLevelG_ge_three_levels`, `weilFormG_eq_of_poleFree`, `chi5v_small`)

## Proposal
Registered in `proposal.md` (commit 371e8c860) before any computation. Script
`compute/sage/golden_ladder/golden_ladder.py` committed in 143d2af8f before its run.

Smoke test (not kept; `J = 8`, `dps = 40`, `N = 120`, `.lake/breathing/cache12.json`): the proposal declares the one
level `x = 4.0000`; it was run at `x = 4.0000` and also at `x = 5.0000`, and with the weights of `ζ` at `x = 3.0000`,
which the proposal does not declare. Returned: `μ_G(4) = 1.300916` (stored value at `J = 64`: `1.300775`),
`μ_G(5) = 0.756726`, `ζ`: `9.8438·10⁻⁴` at 3 (stored at `J = 64`: `9.4525·10⁻⁴`). So `μ_G(5)` at `J = 8` was seen before
the run; no object, hypothesis, control or rule was changed after it.

## Environment
`sage -python` (Python 3.14.3, mpmath 1.4.1, numpy 2.4.4; macOS-26.5.1-arm64). 14 worker processes. Repository commit at
the run: 143d2af8face7ec414b0bbf7c8a8d7b77a1758c5. Started 2026-11-17T05:12:32Z, ended 2026-11-17T05:16:06Z (local date
2026-11-17); 214 s wall, 2275 s summed over the 161 ladder rows.

## Commands (repository root; R = this folder; S = the script; C64 = `.lake/breathing/cache64.json`, sha256
0dce3173157d682a7ad5e147c9e459a9b93a9b815836835684bc0989b1ba50f6; C80 = `.lake/breathing/cache80.json`, sha256
d99f1a1782c5a5f0d55a7f6d109704aeee7cd666f98d85b3bdf4eef683f6e891; neither in git)

    sage -python S run C64 R/data/ladder.jsonl 64 70 360 golden <x = 4.0000, 4.0500, …, 12.0000>          161 rows
    sage -python S run C80 R/data/conv.jsonl 80 70 360 golden 5.0000,6.0000,…,12.0000                     basis size, x_res
    sage -python S run C64 R/data/prec.jsonl 64 100 360 golden 5.0000,8.0000,12.0000                       control C5
    sage -python S run C64 R/data/zeta.jsonl 64 60 300 zeta 3.0000,4.0000                                  control C6
    sage -python S analyze R/data/ladder.jsonl R/data/conv.jsonl R/data/prec.jsonl R/data/zeta.jsonl R

All five ran as one shell command with stdout and stderr to `log.txt`.

## Files
- `data/ladder.jsonl` (161 rows: `x`, `a`, the weights `1 + χ₅(m)` of the prime powers `m < x`, the two lowest
  eigenvalues `mu` on the subspace of zero pole moment to 40 digits, the minimiser's coefficients in the even Legendre
  basis as floats, its pole moment, norm and Rayleigh residuals), `data/conv.jsonl` (8 rows, `J = 80`),
  `data/prec.jsonl` (3 rows, `dps = 100`), `data/zeta.jsonl` (2 rows, the weights of `ζ`), `data/analysis.json`
  (controls, verdict, `x_res`, the basis check, every level's two eigenvalues).
- `RESULTS.md` (written by the analyze stage), `log.txt`.

## Notes
- Control C6 was run at `dps = 60`, `N = 300`, the settings of the stored `breathing_ladder` rows it is compared with
  (the proposal fixes `J = 64` for it and names no precision); the values agree in every stored digit.
- Controls C1, C5 and C6 read `0`: the eigenvalues are stored to 40 significant digits and agree in all of them. In the
  C1 row of `RESULTS.md` the reference is the stored string cut at 31 characters, not rounded, so its last digit shows
  `3` where the rounded value shows `4`.
- Control C2 is asserted by the script at the start of every stage (`check_chi5`); the `0` in the controls line records
  that it did not stop the run.
- The second eigenvalue stays above `0.72` on the whole range: the lowest one is alone near zero.
- Found afterwards (2026-11-17): this run repeats earlier ones that its disclosure did not open. `2026-11-07_golden_arch_ground` computed the archimedean minimum at levels 2, 3, 4 (`0.54703, 0.08250, −0.15433`, `J = 60`; golden margin `2.703, 1.774, 1.301`), `2026-11-07_golden_comb` the golden minimum at the integer levels 3 to 11, and `2026-11-07_golden_split` at 10 to 21 (`J = 80`). The values agree with this run's to the basis size. The three receipts have empty question fields in `compute/INDEX.md`; the search before registration did not open them.
