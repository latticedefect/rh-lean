# grassmann_banach — run

- QUESTION: do the Grassmann approximants (the Weil form with the Euler determinant over the first `k` primes, each prime its whole local factor) satisfy the hypotheses `hpos` and `hbanach` of the sealed `RH.Thesis.BanachWiden.riemannHypothesis_of_banach_approx`? (Tom: "why don't you do the banack with prime and the graassmnina determinent", "Yes, measure them")
- NODES: none edited. Context: the sealed `RH.Thesis.BanachWiden.riemannHypothesis_of_banach_approx`, `RH.Thesis.weilForm`, `RH.Thesis.Transfer.PFLevel`; intake `RH.Sections.Ex_eq_archKernel_sub_logDeriv` (`plans_2026-11-14/sections/`)

## Proposal
`proposal.md`, committed in 58de2a43 before any computation; the script in the next commit, before the run.

## Environment
Sage 10.9 (`sage -python`: numpy, scipy 1.17.1, mpmath), macOS arm64.

## Command (repository root)
    sage -python compute/sage/grassmann_banach/grassmann_banach.py compute/receipts/2026-11-16_grassmann_banach/data
Run: 2026-11-16 07:30:57–07:31:13 EST (16 s wall). Output: `log.txt`, `data/results.json`.

## Differences from the proposal
None in the objects or rules. The H2 rule's POS clause is worded badly in the proposal; it was not reached (every case is NEG
by the witness clause: `E_k` is indefinite at every `n ≥ 3`, `k < π(n)`).
