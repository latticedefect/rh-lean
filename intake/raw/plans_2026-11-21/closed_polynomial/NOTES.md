# closed_polynomial — the Brandt traces of every level from one integer polynomial per rung (2026-11-21)

Tom: "okay buddy we can do it for way more levels but we should be able to pull it out..  I don't think we we know how to
get he closed polynominal out".

Until now the record had the trace identities level by level: kernel-checked on 58 certificates (`q ≤ 293`,
`RH.LevelJoin.HeckeTwo.traceTwo_q`, `traceSq_q`) and checked on LMFDB at 1,224 levels
(`plans_2026-11-20/chessboard_rungs/scratch/lmfdb_rungs.*`). Nothing said where the level enters.

## The closed polynomial (quick test, `scratch/closed_poly.gp`, `.out`; PARI, under a second; not a receipt)

For the rung `2^k` take the diagonal of the modular polynomial, `Φ_{2^k}(X, X) ∈ ℤ[X]`. Its roots are the `j`-invariants
of the curves with a cyclic endomorphism of degree `2^k` (complex multiplication). The level `q` enters only by reducing
the roots mod `q` and asking which are supersingular:

| rung | polynomial (computed) | factorisation | trace |
|---|---|---|---|
| 1 | `Φ₂(X,X) = −X⁴ + 2978X³ + 40449375X² + 17496000000X − 157464000000000` | `−(X − 8000)(X − 1728)(X + 3375)²` | `tr B₂(q)` = number of roots, with multiplicity, supersingular mod `q` |
| 2 | `Φ₄(X,X)`, degree 9, from `Res_z(Φ₂(x,z), Φ₂(z,y)) = Φ₄(x,y)(x−y)³` | `(X − 287496)(X − 54000)²(X + 3375)²(X² + 191025X − 121287375)²` | `tr B₄(q)` = that count + the dimension |
| 3 | `Φ₈(X,X)`, degree 20, from `Res_z(Φ₄(x,z), Φ₂(z,y)) = Φ₈(x,y)Φ₂(x,y)²` | `(X − 16581375)²(X − 287496)²(X + 3375)²(X² − 52250000X + 12167000000)(X³ + 3491750X² − 5151296875X + 12771880859375)²(X³ + 39491307X² − 58682638134X + 1566028350940383)²` | `tr B₈(q)` = that count + `tr B₂(q)` |

Independent side: PARI's trace form of `S₂(Γ₀(q))` (`tr B_n = σ(n) +` the trace of `a_n`). On the 667 prime levels
`5 ≤ q ≤ 5000`:

| rung | mismatches | where |
|---|---|---|
| 1 | 1 | `q = 7` |
| 2 | 2 | `q = 5, 7` |
| 3 | 3 | `q = 7, 23, 31` |

Every mismatch is at a prime dividing one of the rung's discriminants (`−7`; `−15`, `−7`; `−7`, `−23`, `−31`), where two
roots merge mod `q` and the multiplicity over-counts. At every other level the count is exact.

## The coins read off the factorisation

The roots are the class polynomials of the discriminants `t² − 4·2^k`: rung 1: `−4` (1728), `−8` (8000), `−7` (−3375,
double); rung 2: `−16`, `−12`, `−7`, `−15` (the quadratic); rung 3: `−28`, `−16`, `−7`, `−32` (the quadratic), `−23` and
`−31` (the cubics). A root of the class polynomial of `D` is supersingular mod `q` exactly when `q` does not split in
`ℚ(√D)` (Deuring), so each factor is a coin's tails, weighted by its degree (the class number) and its multiplicity. That
gives the rung-1 identity of the record, and for rung 3 a formula the record did not have:

`tr B₈(q) − tr B₂(q) = (1 − χ₋₄) + (1 − χ₋₈) + 2(1 − χ₋₇) + 3(1 − χ₋₂₃) + 3(1 − χ₋₃₁)`,

checked against PARI's traces at all 667 levels with 0 mismatches (the ramified primes included, where the character is 0).

## What this gives and what it does not

- The trace identities for every level are one statement per rung: a fixed integer polynomial, reduced mod `q`. The
  certificates and the LMFDB checks are instances of it.
- The sum of the traces over the levels `q ≤ x` is, root by root, the number of primes `q ≤ x` at which a fixed curve
  with complex multiplication has supersingular reduction. That is the inert-prime count of the outside tree's chain
  (their `ASK`), on our side.
- It does not bound that count. Half the primes are supersingular for each such curve; that the count is within
  `x^{1/2+ε}` of its main term is the open statement, now for a fixed finite list of curves per rung.
- Not in Lean: modular polynomials, supersingular reduction and Deuring's criterion are not in Mathlib or in the record
  as far as searched (`dag/graph.jsonl`, `dag/intake_graph.jsonl` for `modularPolynomial`, `supersingular`, `Deuring`:
  the FLT inputs of `plans_2026-11-16/brandt_ramanujan/` have supersingular places and a Deuring statement as named
  hypotheses).
