# blowup_reader — run

- QUESTION: with every explicit blow-up of the partial Euler product removed exactly (the pole by the Ward term `li(P^{1−s})`, the prime powers the product's tail misses by `M_P`), does the rate of what remains read the zeros' real parts and heights from the primes alone, below the line? (Tom: "there should be a way to take the prime and get a banach fixed point to a polynomimila or closed form", "fix it.. blow ups tell us something")
- NODES: none edited. Context: intake `RH.Sections.hasMellin_grass_sub_xi`, `riemannHypothesis_of_dist_xi` (`plans_2026-11-14/sections/`); the Bridge's `WardGrassmann.riemannHypothesis_of_wardConvergence` (not in this DAG)

## Proposal
`proposal.md`, committed in 10d618be before any computation; the script in ba4b6b53, before the run.

## Environment
Sage 10.9 (`sage -python`: numpy, mpmath), macOS arm64.

## Commands (repository root)
    sage -python compute/sage/blowup_reader/blowup_reader.py compute/receipts/2026-11-16_blowup_reader/data
    sage -python compute/sage/blowup_reader/br_posthoc.py compute/receipts/2026-11-16_blowup_reader/data/results.json compute/receipts/2026-11-16_blowup_reader/data/posthoc.json
Run 1: 2026-11-16 10:23:01–10:26:37 EST; it printed every number but failed writing `results.json` (a numpy bool in C1's
`pass`). Fixed (`bool(...)`, nothing else changed; commit with the post-hoc script) and run 2 repeated it: identical printed
values, `log.txt`, `data/results.json`. Post hoc: `data/posthoc.json`.

## Differences from the proposal
None in the objects or rules. The registered reader (slope of `log(h_P log P)`) uses `Ei(x) ≈ eˣ/x`, which needs
`x = (β − σ) log P ≫ 1`; at `σ = 0.45`, `P = 10⁸`, `x ≈ 0.9`. Noticed after run 1; the exact-`Ei` reader is post hoc and does not
change the verdict.
