# linear_gram — run

- QUESTION: is the pole-free Weil form on a window span the Gram of level vectors assigned linearly to the window, `v_g = Σ_n g(log n − a − L/2) n^{−σ} B(n)P` (the Gross height Gram `⟨T_m v, T_n v⟩` with the window as coefficients), in the Eichler metric, in its two Fricke sectors, or in the pencil metric, for the `η` row, the trivial row and the photon at `p = 5003, 20021, 50021`? (Tom: "what about gross matrixs", "Yes, fix and run")
- NODES: none edited. Context: RH_Thesis_DeBruijnBudget_heightGram_posSemidef, RH_Thesis_BornHeight_nonempty_construction_iff, RH_LocalWeil_pen_orbit_eq (sealed); intake `RH.YMPositivity.rh_of_brandt_realisations`

## Proposal
`proposal.md`, committed in f9fe2a52 (2026-11-14) before any computation. The script was committed in 7ddc18e9 before the run;
its only earlier execution was a smoke test at `p = 1013` (not a registered level), output in a scratch folder.

## Environment
Sage 10.9 (`sage`, `sage -python`: Python 3.14.3, numpy 2.4.4, scipy 1.17.1), macOS 26.5.1 arm64, 15 cores.

## Commands (repository root)
    sage compute/sage/linear_gram/linear_gram.sage 5003 12 23200 60 compute/receipts/2026-11-14_linear_gram/data
    sage compute/sage/linear_gram/linear_gram.sage 20021 12 374600 0 compute/receipts/2026-11-14_linear_gram/data
    sage compute/sage/linear_gram/linear_gram.sage 50021 12 214419 0 compute/receipts/2026-11-14_linear_gram/data
    sage -python compute/sage/linear_gram/linear_gram.py compute/receipts/2026-11-14_linear_gram/data 5003 20021 50021
    /usr/bin/python3 compute/sage/linear_gram/lg_tables.py compute/receipts/2026-11-14_linear_gram/data > compute/receipts/2026-11-14_linear_gram/tables.md
    (cd compute/sage/linear_gram && sage -python lg_posthoc.py ../../receipts/2026-11-14_linear_gram/data)     # after the run
Rows: 2026-11-14 14:06:59–14:07:57 EST (58 s). Forms, null and controls: 14:09:14–14:09:26 EST (12 s). Seed 20261114.

## Files
* `log_rows.txt`, `log.txt`: the two stages' printed lines.
* `data/results_<p>.json`: per level the controls C1, C2 and, per span (cosine, sine), every candidate (`d` and best scalar
  per target, `d` against the pieces, inertia, mirror cosine, the parts inside and outside the level's window, the null's
  minimum, 1st and 5th percentile, median, maximum and the share of null draws at or below the candidate), the wrong-level
  table, C3, C4.
* `data/posthoc.json`: the two items computed after the run (`RESULTS.md`, "After the run").
* `tables.md`: every number of `results_<p>.json` as tables (`lg_tables.py`, formatting only).
* `data/rows_<p>.npz` (the theta-series rows, 0.2 / 3.9 / 1.9 MB) are not committed (`compute/receipts/**/*.npz` is ignored);
  the first three commands regenerate them in under a minute.

## Differences from the proposal
* The photon has no spectrum to randomise: its candidates have no null (the proposal's null was "the same maps and forms").
* The wrong-level control is run for every pair of levels whose rows reach: the windows of 5003 (rows of 20021 and 50021),
  20021 (rows of 50021) and 50021 (rows of 20021). The window of 20021 from the rows of 5003 is not computable (those rows stop
  at 23200 < 185²). H3, which uses this control, was not evaluated (no candidate below 0.3).
* C1's paper identity is run with two readings of the character: the primitive `χ₋₃` as the proposal wrote it, and the same
  character taken mod 108 (zero at 2 and 3), which is the weight-1 form's own.
* C2's inertias use the tolerance `10⁻⁹·max|λ|`; eigenvalues below it are counted as zero (`RESULTS.md`).
* Three script files instead of one: `linear_gram.sage` (rows), `linear_gram.py` (forms, null, controls), both committed
  before the run; `lg_tables.py` (tables) was written while the rows were building and `lg_posthoc.py` after the run.
