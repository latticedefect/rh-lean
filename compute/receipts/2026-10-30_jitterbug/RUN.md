# jitterbug -- 2026-10-30

## Proposal
- QUESTION: Tom ("what if it was dynamic geometric like the jitterbug"): deform a 2D lattice continuously through arithmetic points
  (Epstein zeta of `x² + t·xy + c·y²`) and watch the positivity of the Weil window form; do the class-number-one points stay at the float
  floor while generic `t` go negative?
- HYPOTHESIS: registered in proposal.md (commit 4711524) before any computation; no repair after any timing probe.
- NODES: none.

## Environment
`sage -python` (Sage 10.9: numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1, float64). Scripts in `compute/sage/jitterbug/`:
`jb_core.py` (lattice values, semigroup, Λ_Q recursion, kernel, form), `jitterbug.py` (one `(c, t, a)` with two J),
`validate.py` (V1-V5), `make_jobs.py`, `tabulate.py`; post-hoc: `make_jobs_onset.py`, `tabulate_onset.py`.

## Commands (from the repository root)
    R=compute/receipts/2026-10-30_jitterbug
    sage -python compute/sage/jitterbug/validate.py $R/data/validate_V1-V5.txt
    python3 compute/sage/jitterbug/make_jobs.py $R > $R/data/jobs.txt
    xargs -L1 -P 14 sage -python compute/sage/jitterbug/jitterbug.py < $R/data/jobs.txt > $R/data/log.txt     # 128 processes
    python3 compute/sage/jitterbug/tabulate.py $R 1,1.5,2,2.5 > $R/tables.md
    # post-hoc, not registered:
    python3 compute/sage/jitterbug/make_jobs_onset.py $R > $R/data_onset/jobs.txt
    xargs -L1 -P 14 sage -python compute/sage/jitterbug/jitterbug.py < $R/data_onset/jobs.txt > $R/data_onset/log.txt     # 42 processes
    python3 compute/sage/jitterbug/tabulate_onset.py $R >> $R/tables.md

Wall clock: scored grid 23:14:06 - 23:15:13 EDT (128 processes, 14 in parallel, 2-8 s each; cap 75 min); onset runs 23:19 - 23:20; validation about 3 min.
Before the grid two single probes ran for timing/sanity (`(c, t, a) = (1, 0.3, 2.5)`, J = 40, 60), scratch only, not used.
Validation notes: the first V4 used a zero list that the theta integral cannot extend above τ ≈ 19 (cancellation of `Λ ~ e^{−πτ/2}`); the
comparison is made against the estimated missing-tail weight (see RESULTS). The first V5 flagged two points because of a rounding-key bug in the check itself (fixed, see RESULTS).
Files: `data/c<path>_t<t>_a<a>.json` (λ_min first four eigenvalues per J, Gram condition, ground-state Fourier zeros on [0,120], |U|, prime weight),
`data_onset/`, `tables.md`, `data/validate_V1-V5.txt`. All files are under 2 MB, all committed.
