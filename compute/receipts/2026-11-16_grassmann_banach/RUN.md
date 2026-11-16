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

## Run 2 (addendum A, committed in 895194fb before the run; script in cd344246)
    sage -python compute/sage/widen_budget/widen_budget.py polys 80 .lake/grassmann_banach/wb_cache80.json      # 07:4x–08:35 EST
    sage -python compute/sage/grassmann_banach/grassmann_banach_run2.py .lake/grassmann_banach/wb_cache80.json compute/receipts/2026-11-16_grassmann_banach/data/run2.jsonl
Run: 2026-11-16 08:35:23–08:39:17 EST (4 min, 14 workers). Output: `log_run2.txt`, `data/run2.jsonl`, `data/run2_analysis.txt`
(the registered rules applied by a reader script, printed in full). The cache is not in git (regenerable; `.lake/` ignored).
`widen_budget.py` at HEAD differs from a5fd555a only in its report stage; `level` and `cmin` are unchanged.
Differences from addendum A: none in the objects or rules. The H2 rule's pencil witness is a single direction per `(S, p)`; where its
next error is not `J`-stable the case is reported undecided.
