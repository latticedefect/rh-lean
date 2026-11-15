# ward_sections — run

- QUESTION: in the norm of the sections door, how far is the Ward-corrected Grassmann product `R_P(s) = ∏_{p≤P}(1 − p^{−s})·exp(li(P^{1−s}))` from the ground state as `P` grows (the mean square of `KΓℝ(s)(ζ(s)R_P(s) − 1)` on the lines `Re s = σ`), and what height does the door's certificate reach with it? (Tom: "grasmanian deterimintn?", "Yes, write it")
- NODES: none edited. Context: intake `RH.Sections.mellin_bound`, `zeta_ne_zero_of_close`, `hasMellin_grass_sub_xi`, `euler_error_le` (`intake/raw/plans_2026-11-14/sections/`); the sealed `RH_riemann_hypothesis_of_zeta_ne_zero`; the Bridge's `WardGrassmann` (not in this DAG)

## Proposal
`proposal.md`, committed in 08e372a9 (2026-11-14) before any computation. The script was committed in 910bcb0d before the
run; its only earlier executions were two smoke runs at `P = 50, 500` on a coarse grid (not registered values), output in a
scratch folder.

## Environment
Sage 10.9 (`sage -python`: Python 3.14.3, numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1), macOS 26.5.1 arm64, 15 cores.

## Commands (repository root)
    sage -python compute/sage/ward_sections/ward_sections.py compute/receipts/2026-11-14_ward_sections/data
    /usr/bin/python3 compute/sage/ward_sections/ws_tables.py compute/receipts/2026-11-14_ward_sections/data > compute/receipts/2026-11-14_ward_sections/tables.md
    sage -python compute/sage/ward_sections/ws_posthoc.py compute/receipts/2026-11-14_ward_sections/data      # after the run
Run: 2026-11-14 21:54:04–21:56:20 EST (136 s wall; the script's own count 134 s).

## Files
* `log.txt`: the run's printed lines.
* `data/results.json` (43 kB): every number: `J` (Ward and raw) on the nine lines at the five `P`, the rule fields of H1 and
  H3, the certificate (`D²`, reach, the `σ` of the reach, the reach at the midpoint) for the four strips, C0–C4 with every
  case of C1, the pointwise table.
* `data/posthoc.json`: slopes and the extrapolated reach, computed after the run from `results.json` only.
* `tables.md`: `results.json` as tables (`ws_tables.py`, formatting only).

## Differences from the proposal
* **The counterterm's branch.** The proposal writes `exp(Ei((1−s) log P))` without naming the branch. The object meant is
  the Bridge's entire function, equal to `exp(li(P^{1−s})) = exp(−E₁((s−1) log P))` on `Re s > 1`; on `Re s < 1` that is
  minus the exponential of the principal `Ei((1−s) log P)`. The first smoke run used the principal branch, gave
  `ζR_P → −1`, and was corrected before the script was committed (header of the script; control C0 checks the counterterm
  against mpmath and its continuity across `s = 1`).
* C4's grid: step `0.005` in `y` (the earlier run used 24001 points); the proposal fixed no step.
* `ws_tables.py` was written while the run was computing, `ws_posthoc.py` after it.
* The proposal's extrapolation "from the fitted slope" is done twice in `posthoc.json`: with the slope of `log D²` between
  `10²` and `10⁶`, and with the slope of the last decade.
