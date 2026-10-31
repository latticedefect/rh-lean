# prime_weight -- 2026-10-30

## Proposal
- QUESTION: Tom ("did you write it down and then try the next test"): how close is ζ's prime coefficient to the edge of
  positivity of the window form at x = 2.99, and does the ground state locate the zeros only at the arithmetic value?
- HYPOTHESIS: registered in proposal.md (commit c9bc8bd) before any computation.
- NODES: none.

## Environment
`sage -python` (Sage 10.9, mpmath 40 digits). Script `compute/sage/ground_state/prime_weight.py` (c9bc8bd).

## Commands (from the repository root)
    sage -python compute/sage/ground_state/prime_weight.py compute/receipts/2026-10-30_prime_weight/data/prime_weight.json

Wall clock: 21:13:17 – 21:13:43 EDT (cap 30 min). The upper crossing is a linear estimate from the registered
finite-difference derivative, bracketed by the registered scan (no extra computation).
