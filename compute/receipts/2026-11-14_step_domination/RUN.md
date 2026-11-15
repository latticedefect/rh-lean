# step_domination — run

- QUESTION: where in `τ`, and by how much, does the inequality of the sealed level-to-level step fail, `Δ_n(τ; ε) = (K_{n+1} + 2Π_{log(n+1)})(τ) − (1−ε)(K_n + 2Π_{log n})(λτ) ≥ 0`, for the sealed kernels and for the determinant's kernel `Ex`, and can frequencies beyond `log(n+1)` repair it? (Tom: "you need someone to get you to all levels.. here it is", "Yes, measure it")
- NODES: none edited. Context: RH_Hammer_WeilCohnElkies_fullLevel_succ_of_domination, RH_Hammer_WeilCohnElkies_step_domination_eventually, RH_Hammer_WeilCohnElkies_weilForm_eq_kernel_photon, RH_Hammer_WidenEps_kernel_ineq_fails_at_zero (sealed); intake `RH.Sections.Ex_eq_archKernel_sub_logDeriv`

## Proposal
`proposal.md`, committed in d23a726b (2026-11-14) before any computation; **amendment 1** committed in e2ac1f50 before any
registered value was computed (the linear program of the first version is ill-posed on a bounded range of `τ`; replaced by the
step as a form on a window basis). The script was committed in 312bcd9b before the run; its only earlier executions were smoke
runs at `n = 20`, `ε = 0.3` on short grids (not registered values), output in a scratch folder.

## Environment
Sage 10.9 (`sage -python`: Python 3.14.3, numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1), macOS 26.5.1 arm64, 15 cores.

## Commands (repository root)
    sage -python compute/sage/step_domination/step_domination.py compute/receipts/2026-11-14_step_domination/data
    sage -python compute/sage/step_domination/sd_posthoc.py compute/receipts/2026-11-14_step_domination/data      # after the run
Run: 2026-11-14 23:12:42–23:12:57 EST (15 s wall; the script's own count 12 s).

## Files
* `log.txt`: the run's printed lines.
* `data/results.json`: controls C1–C4, C5′, C6, C7; M1 (per `n`, `ε`, kernel: negative fraction, minimum, its `τ`, the last
  negative grid point); M2′ (per `n` and basis size: the least eigenvalues of the level form, full and photon-free, of the
  stretched lower form, of the step form at the three `ε`, and `κ_n`); the rule fields and the verdict.
* `data/posthoc.json`: the basis-convergence check made after the run (`sd_posthoc.py`), sizes 24 to 96.

## Differences from the proposal
* Amendment 1 (above), made before the run.
* A value `400.0` (or within `0.002` of it) for "the last negative `τ`" means the failures run to the end of the scanned
  range; the run does not say where they stop.
* Control C7 failed its registered tolerance (`RESULTS.md`); by the registered rule the verdict is INCONCLUSIVE.
* `sd_posthoc.py` was written after the run, because of C7.
