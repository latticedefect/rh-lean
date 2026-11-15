# step_domination_v2 — run

- QUESTION: with a window basis that converges (the box added), is the sealed level-to-level step false as a form, i.e. is there a level-`(n+1)` window on which `W_{n+1}(g) − (1−ε)·W̃_n(g) < 0` at `ε = 1/2`, and how large can the weight `1 − ε` on the level below be (`κ_n`)? (Tom: "fix it and prove"; the rerun of `2026-11-14_step_domination`, whose control C7 failed)
- NODES: none edited. Context: RH_Hammer_WeilCohnElkies_fullLevel_succ_of_domination, RH_Hammer_WeilCohnElkies_weilForm_eq_kernel_photon (sealed)

## Proposal
`proposal.md`, committed in 1a9fa471 (2026-11-14) before any computation with the new basis. The script was committed in
22e4a349 before the run; its only earlier executions were smoke runs at `n = 20`, `N = 12` (not registered values).

## Environment
Sage 10.9 (`sage -python`: Python 3.14.3, numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1), macOS 26.5.1 arm64, 15 cores.

## Commands (repository root)
    sage -python compute/sage/step_domination/step_domination_v2.py compute/receipts/2026-11-14_step_domination_v2/data
Run: 2026-11-14 23:27:19–23:27:41 EST (22 s wall).

## Files
* `log.txt`: the run's printed lines. `data/results.json`: C8, C5′, C7 at the three sizes, and per `n` and size the least
  eigenvalues (level form on all windows and photon-free, stretched lower form, step form at `ε = 1/2, 1/10`), `κ_n`, the
  Gram matrix's condition number, the rule fields and the verdict.

## Differences from the proposal
None in what was computed. `κ_n` is computed with the registered tolerance `10⁻⁹` on the least eigenvalue; at `n = 3, 4`
the printed `κ` (`1.6·10⁻⁷`, `1.4·10⁻⁸`) is that tolerance divided by the slope, not a resolved value (`RESULTS.md`).
