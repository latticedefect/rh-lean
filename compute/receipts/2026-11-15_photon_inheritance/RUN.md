# photon_inheritance — run

- QUESTION: is the photon-free minimum of the Weil form one level up bounded below by the full form's least value (the photon's margin as an eigenvalue), `λ_PF(x+1) ≥ λ_full(x)`, on the levels `x = 2.0 … 5.5`, and how much widening is one photon worth? (Tom: "so what does the photon do at the widening step", "Yes, test it")
- NODES: none edited. Context: RH_Stitch_TransferStep_widen_core_ge_three (open), RH_Hammer_WeilCohnElkies_weilForm_eq_kernel_photon (sealed)

## Proposal
`proposal.md`, committed in c8fb7bf8 (2026-11-15) before any computation. The script was committed in b48ce2f3 before the
run; its only earlier execution was a smoke run at `x = 2.25, 3.25`, `N = 12` (not registered values).

## Environment
Sage 10.9 (`sage -python`: Python 3.14.3, numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1), macOS 26.5.1 arm64, 15 cores.

## Commands (repository root)
    sage -python compute/sage/photon_inheritance/photon_inheritance.py compute/receipts/2026-11-15_photon_inheritance/data
Run: 2026-11-15 00:18:05–00:19:57 EST (112 s wall).

## Files
* `log.txt`: the run's printed lines. `data/results.json`: per level and basis size the full form's least and second
  eigenvalues, the photon-free minimum, the pole-free form's two lowest eigenvalues, `R`, the margin, the full minimiser's
  `M₀²/‖g‖²`; the lists of resolved levels; the rows of H1 and H2; the overlaps of H3; controls C1–C4; the verdict.

## Differences from the proposal
None.
