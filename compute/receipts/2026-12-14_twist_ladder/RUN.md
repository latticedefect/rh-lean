# twist_ladder — 2026-12-14

Tom, 2026-12-14: "or hamming, we seem to have a match and see how it changes in dimension or projection", then "Yes,
build it" ("put it all in the tree").

The Lean is `Vendor/Whole/Dec14/TwistLadder/TwistLadder.lean` (`RH.TwistLadder`). This run re-derives its numbers in
Sage on the same models (the same polynomials `Xⁿ + R(X)` and trace bits), reads the Lean file's spectrum tables to
compare, and runs the Turyn experiment (D), which has no Lean claim. Earlier runs of the idea: `2026-12-14_code_ladder`
and `2026-12-14_code_descent` (the Hamming / Reed–Muller codes, Golay by Turyn's construction at `n = 3`); none
computed the inversion twist's spectra, the curve counts or the tower.

## Proposal (written before the run)
- QUESTION: The twist is inversion `π(x) = x⁻¹` (`0 ↦ 0`) on `𝔽_{2ⁿ}`. (A) For `n = 3..8`, on the bit-vector models of
  `RH.TwistLadder` (`𝔽₂[X]/(Xⁿ + R(X))`, trace = bit `b`): the differential uniformity, the Walsh spectrum
  `W(u, v) = Σ_x (−1)^{Tr(u π(x) + v x)}` (`u ≠ 0`) by direct summation, its maximum against `2^{(n+1)/2}`,
  `2·2^{n/2}` and `1 + 2·2^{n/2}`; `W(u, v) = K(uv)`; the Kloosterman value counts against the Lean tables
  `spectrum_n`. (B) `#E_a(𝔽_q)` for `E_a : y² + xy = x³ + a` by Sage's `EllipticCurve.cardinality()` (`a ≠ 0`,
  `n = 3..8`) and by brute force (every `a`, `n = 3..6`), against `q + K(a)`; the sign of `t = q + 1 − #E`; Hasse.
  (C) `n = 3`, `k = 1..4`: `K` over `𝔽_{8^k}` at `a ∈ 𝔽₈` against `1 − V_k(1 − K₈(a), 8)`; `a = 0` as a control; the
  angle form `1 − 2q^{k/2} cos kθ`; `Tr_{nk} = Tr_n ∘ Tr_rel`; the embedding tables `𝔽₈ → 𝔽_{2^{3k}}` used by the Lean.
  (D) Turyn one level up: `C = RM(2, 5)` `[32, 16, 8]` on `𝔽₃₂` (the Lean model `n = 5`), `π(C)` its twist by
  inversion, `T = {(a + x, b + x, a + b + x) : a, b ∈ C, x ∈ π(C)}`: dimension, self-duality, double evenness,
  `C ∩ π(C)`, minimum weight (Sage's `minimum_distance()` with a time limit, then a two-information-set enumeration,
  then random information sets for low-weight counts); the untwisted control `x ∈ C`.
- HYPOTHESIS: (A) uniformity 2 for odd `n`, 4 for even `n`; spectra as in the Lean tables; `max |W| = 4, 8, 12, 16,
  20, 32`; almost bent only at `n = 3`. (B) `#E_a = q + K(a)` for every `a`, so `t = 1 − K(a)`. (C) the tower holds
  for every `a ≠ 0`, `k = 1..4`, and fails at `a = 0` (`K = 0` at every level). (D) `T` and the control are
  `[96, 48]` doubly-even self-dual (forced by the construction); `C ∩ π(C) = {0, 1}` (the Golay pattern);
  `d(T) = 16`; `d(control) = 8`.
- REFUTES (stop, a Lean statement contradicted): any mismatch in (A)–(C) with the Lean statements (spectrum tables,
  uniformity, the curve count, the tower for `a ≠ 0`, the trace tower). The hypotheses in (D) are predictions only; a
  different `d` or intersection refutes them, not a theorem.
- NODES: (none)

## Run
- command: `sage -python compute/sage/twist_ladder/twist_ladder.py > compute/receipts/2026-12-14_twist_ladder/log.txt`
- python: Sage's Python 3.14.3 with numpy 2.4.4 (SageMath 10.9, 2026-05-04)
- machine: Darwin arm64
- repo commit: see `git rev-parse HEAD` at the parent's commit (script, Lean module and this file uncommitted at the
  run)
- parameters: (A) all `u ≠ 0`, `v` and all `a ≠ 0`, `b`, exactly; (B) every `a`; (C) every `a ∈ 𝔽₈`, `k = 1..4`;
  (D) Sage's `minimum_distance()` (GAP method; Guava is not installed) in a child process stopped after 300 s; the
  two-information-set enumeration takes every message of weight `≤ 8` (twisted) or `≤ 4` (control) on two disjoint
  information sets covering all 96 coordinates, so every codeword of weight `≤ 17` (resp. `≤ 9`) is found; then 400
  (resp. 50) random information sets with messages of weight `≤ 2`, seeds 1 and 2.
- history: the Lean constants (primitive polynomials with a one-bit trace, the spectra, the embedding exponents) were
  first computed in scratch Sage runs before the Lean was written; (A)–(C) were therefore known before this script ran.
  (D) was not computed before the proposal. Two development runs of this script were stopped and fixed (a missing
  `VectorSpace` import; Sage's GAP minimum distance ignoring `alarm`, now run in a child process); the first complete
  development run used weight `≤ 7` for `T` (`d ≥ 16`, a weight-16 word found); the final run uses `≤ 8` so the count
  of weight-16 words is exact. The log here is the final run.
- wall time: 643 s in the script (10 min 53 s with Sage start-up), of which 600 s are the two stopped GAP runs
- log: log.txt
