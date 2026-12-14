# alpha_digits — 2026-12-14

Tom, 2026-12-14: "Yes, build them" (the full α fixed point with its digits, in the tree). His rulings on the digits:
"its not fited the resolvent is from lfmdb", "astra posioned it I coorected it", "we don't trust the lean its older".

The Lean is `Vendor/Whole/Dec14/AlphaDigits/AlphaDigits.lean` (`RH.AlphaDigits`). This run rebuilds every object of that
module in Sage, from the tree's sources (the matrix `B167` from `Definitions/Def_RH_Thesis_Framework_Brandt.lean`, the
certificates and the digit vector from the Lean file itself), and checks each Lean statement against it. It also
computes what the Lean does not prove: the degree-16 polynomial `F`, its irreducibility, and `β*` to 60 digits by two
routes. Earlier runs of the idea: the thesis receipt `06_alpha/sage/21_alpha_theorem_from_167.sage` (read-only, not
rerun here) and `2026-12-14_gap_survival` (the `δ = 0` fixed point only).

## Proposal (written before the run)
- QUESTION: Do the statements of `RH.AlphaDigits` hold when every object is rebuilt in Sage from the tree's sources?
  (1) the invariants of `B₂(167)`: `σ_k` (k ≤ 16), `H`, `n_c`, `N_{B₆} = Tr T₆₄`, the golden plane `B V = V G`, `r`, `b`,
  the right-hand side; (2) the corner matrix `A` rebuilt from the functionals of `g(z) = Σ c_k z^k`, `det A`, the `LU`
  and left-inverse certificates, the unique solution `c`, `δ`; (3) the fixed point: `P = charpoly B₂(167)`,
  `F(x) = (x − 122 − δ)P(x) − xP'(x)`, its degree, irreducibility over `ℚ`, its real roots above 3, `β*` to 60 digits by
  two routes (roots of `F`; iteration of the eigenvalue map), the Lean window and the two kernel certificates `lo_cert`,
  `hi_cert` recomputed with exact fractions.
- HYPOTHESIS: every check holds; `F` has degree 16, is irreducible, and has exactly one real root above 3, inside
  `(137.035999083999997850019, 137.035999083999997850020)`.
- REFUTES: any mismatch between a Lean statement and its Sage value; `det A ≠ −768`; `A c ≠ rhs`; more than one real
  root of `F` above 3, or none in the window; a certificate inequality false in exact arithmetic. Stop (a Lean statement
  contradicted): any of these.
- NODES: (none)

## Run
- command: `sage -python compute/sage/alpha_digits/alpha_digits.py > compute/receipts/2026-12-14_alpha_digits/log.txt`
- python: Sage's Python 3.14.3 (SageMath 10.9, 2026-05-04)
- machine: Darwin arm64
- repo commit: e922abf84c422294af75f172c173e3fa55fbdbed (script, Lean module and this file uncommitted at the run)
- parameters: exact arithmetic over `ℤ`, `ℚ` and `ℤ[i]` for every certificate; `RealField(400)` for the roots of `F` and
  `P` and for 40 iterations of `f` from 137; tolerance 1e−100 between the two routes to `β*`
- wall time: 0.2 s (3.2 s with Sage start-up)
- log: log.txt. The script was run three times. Run 1: one check failed, by the script's own error: 20 iterations of
  `f` from 137 (|f'| = 2.5e−4, so an error near 1e−72) could not meet the 1e−100 tolerance; changed to 40 iterations
  (marked in the script). Run 2: all checks pass. Run 3 (the log here): a post-hoc block, not in the proposal and
  marked in the script and the log, compares the characteristic polynomial of the tree's `B₂(167)` with LMFDB's `T₂`
  characteristic polynomials of the newforms 167.2.a.a and 167.2.a.b, fetched on 2026-12-14 through the LMFDB connector
  (`mf_hecke_charpolys`, the query is in the script) and entered as constants. Every other line of run 3 is identical to
  run 2.
