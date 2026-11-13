# leeyang_tied_scale_m7 — run

## Proposal
- QUESTION: For M = 1..7 and sigma tied to the zeros (sigma*gamma_M <= pi < sigma*gamma_{M+1}), is prod_j (z^2 - 2cos(sigma*gamma_j)z + 1) the diagonal partition function of a ferromagnet on 2M sites, and does the periodic approximant approach Xi/Xi(0) on |t| <= 10?
- HYPOTHESIS: Every M <= 7 has a registered sigma that passes the necessary conditions and is solved (r <= 1e-8); E(7) < E(3); solver control passes.
- REFUTES: R1: some M <= 7 fails at every registered sigma (a necessary condition, or no start reaches r <= 1e-4). R2: E(7) >= E(3).
- NODES: RH_ConnectRuelle_rh_of_leeYang_ising_diagonal, RH_ConnectRuelle_rh_of_xiIsLeeYangLimit
- registered: proposal.md, commit 08b847c5 (the design of df10a293)

## Run A
- command: `sage -python compute/sage/leeyang_tied_scale_m7/leeyang_tied_scale_m7.py 1 7 0 ""`
- python 3.14.3, numpy 2.4.4, mpmath 1.4.1
- machine: macOS-26.5.1-arm64-arm-64bit-Mach-O
- repo commit: ffe13625abcc24e6a8f5b61d3f1b23cb8b5a6d89
- parameters: `{"MMIN": 1, "MMAX": 7, "budget_s": 0.0, "fracs": [0.25, 0.5, 0.75], "starts": 12, "dps": 30, "solved": 1e-08, "fail": 0.0001, "grid": "rho 0..10 step 0.5, 24 angles", "seed": "20261110 + 100 M + round(4 f)", "control_seed": 7, "jacobian": "exact", "processes": 4}`
- wall time: 294.6 s
- log: log.txt; data: data/rows.json, data/rows.jsonl

## Run B
- command: `sage -python compute/sage/leeyang_tied_scale_m7/leeyang_tied_scale_m7.py 8 8 3600 _m8` (same environment), started
  after run A; finished inside its budget (1525.1 s); log: log_m8.txt; data: data/rows_m8.json, data/rows_m8.jsonl, data/m8_table.md.

## Notes (added by hand after both runs)
- Script `compute/sage/leeyang_tied_scale_m7/leeyang_tied_scale_m7.py` committed in e352a851 before its run. Smoke test after the
  registration and before that commit, with the output redirected by `LYT_OUT` to `.lake/lyt_smoke/` (not kept): run A's code at
  `M = 1, 2` (reproduced the old rows), and the budget path at `M = 6` with a 2 s budget (stopped and recorded the three scales as
  unfinished). Nothing of `M ≥ 7` was computed before the run.
- Environment: `sage -python` (Python 3.14.3, numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1; macOS-26.5.1-arm64), 4 worker processes,
  `OPENBLAS_NUM_THREADS = OMP_NUM_THREADS = VECLIB_MAXIMUM_THREADS = 1`; the machine was shared with other runs.
- Wall clock (EST): run A Thu Nov 12 21:33:03 – 21:37:59 (294.6 s; `M = 7`: 146.7, 70.4, 54.1 s per scale); run B 21:37:59 –
  22:03:26 (`M = 8`: 464.5, 630.3, 428.4 s per scale). The old run had not finished `M = 7`'s first scale in 1 h 35 min with
  finite-difference Jacobians on one core.
- The repo commit printed above (ffe13625) is the checkout's HEAD at the end of run A (other agents commit on `main`); the script and
  proposal are those of e352a851 and 08b847c5.
- Per-start residuals, `nfev`, scipy status and wall time are in `starts` of every solved row in the data files.
