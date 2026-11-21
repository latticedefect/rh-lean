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

## In Lean (`ClosedPolynomial.lean`, `ClosedCerts.lean`; `build.sh`: 8 s + 29 s, no error)

Built with `sh build.sh` (compiles the intake `HeckeTwoTrace`, then both files, into `.lake/closed_polynomial_scratch/`).
Two `sorry`, both general statements of Deuring's criterion; every per-level theorem prints the standard axioms only.
The Lean is regenerated from data by `scratch/fill_template.py` (PARI polynomials `scratch/lean_polys.gp`, `.out` into
`scratch/ClosedPolynomial.template.lean`) and `scratch/gen_closed_certs.py` (the 58 levels into `ClosedCerts.lean`).

| statement | says | status |
|---|---|---|
| `coeff_sq_add_C_pow` | `[x^k](x² + v)^n = v^(n−k/2) C(n, k/2)` for even `k`, else 0 | proved, any commutative ring |
| `coeff_tri_pow`, `triCoeff` | `[x^(2m)](x³ + ax + b)^m` is a closed binomial sum | proved |
| `coeff_uv_pow`, `uvCoeff` | `[x^(2m)](x³ + ux² + vx)^m` is a closed binomial sum | proved |
| `hasse_tri`, `hasse_uv` | for integer coefficients and odd `q`: Hasse invariant `= 0` iff `q` divides an integer sum (`triF`, `uvF`, binomials by factorials) | proved; this is the computable model the kernel evaluates (an earlier list-polynomial model took ~9 s a level at `q = 293`; the closed sum takes well under 1 s) |
| **N1** `hasse_1728` | `j = 1728` supersingular mod prime `q ≥ 5` iff `χ₋₄(q) = −1` | proved in general (the sum reduces to `±C(m, m/2)`, not divisible by `q` since `m < q`) |
| **N2** `hasse_8000` | `j = 8000` supersingular iff `χ₋₈(q) = −1` | `sorry` in general (Deuring for `ℚ(√−2)`; the docstring says what a proof needs); kernel-checked at all 58 levels (`hasse_8000_q`) |
| **N3** `hasse_3375` | `j = −3375` supersingular iff `χ₋₇(q) = −1`, `q ≠ 7` | `sorry` in general (Deuring for `ℚ(√−7)`); kernel-checked at all 58 levels (`hasse_3375_q`) |
| `ssRootsTwo_of` | the three criteria and `±1` characters give `2 · ssRootsTwo q = traceTwoZ q` | proved |
| **N4** `ssRootsTwo_eq_coins` | `2 · ssRootsTwo q = traceTwoZ q`, prime `q ≥ 5`, `q ≠ 7` | proved from N1–N3 (inherits the two `sorry`); sorry-free at all 58 levels (`ssRootsTwo_q`) |
| ext 1 `trace_eq_ssRoots_q` | `tr B₂(c_q) = ssRootsTwo q` | 58 levels, from `traceTwo_q` and `ssRootsTwo_q`; sorry-free |
| ext 2 `traceEight_q` | `tr(B₂³) − 5 tr B₂ = traceEightZ q` (rung-3 coin formula) | `decide +kernel` at all 58 levels, the triple sum directly; holds at 23 and 31 with the character 0; no level failed |
| ext 3 `traceFourZ`, `traceSqZ_eq_four`, `ssCount_mass`, `traceSqZ_ssCount` | `2(tr B₄ − n) = (1−χ₋₄) + 2(1−χ₋₃) + 2(1−χ₋₇) + 4(1−χ₋₁₅)`; with `12n = (q−1) + 3(1−χ₋₄) + 4(1−χ₋₃)` (from the record's `dimSubMass_eq_prime`) the record's `traceSqZ q n` is `6 · traceFourZ q + 36n` | proved in general; `traceFour_q` at all 58 levels from the record's `traceSq_q` and `ssCount q = n` |
| ext 4a `phi4diag_expand`, `phi8diag_expand` | the diagonals as explicit integer polynomials (degrees 9 and 20) | proved by `ring` |
| ext 4b `phi4`, `phi4_diag`, `bezA`, `bezB`, `phi4_bezout`, `phi4_of_phi2` | bivariate `Φ₄` (PARI: `Res_z(Φ₂(x,z), Φ₂(z,y))/(x−y)³`); `phi4 x x = 2 · phi4diag x` (the factor is 2, not ±1); `Φ₄(x,y)(x−y)³ = A Φ₂(x,z) + B Φ₂(z,y)` with PARI's `polresultantext` cofactors; so `Φ₂(x,z) = Φ₂(z,y) = 0 → Φ₄(x,y)(x−y)³ = 0` | proved by `ring` in any commutative ring |
| ext 5 `f287496`, `f54000`, `f16581375`, `jW_*`, `*_rational_roots` | models `x³ − 11x − 14`, `x³ − 15x + 22`, `x³ − 595x − 5586` with their `j` (and the three rung-1 models') by `norm_num`; the roots lie on `phi4diag`, `phi8diag` | proved |
| ext 5 `hasse_287496_q`, `hasse_54000_q`, `hasse_16581375_q` | supersingular iff `χ₋₄`, `χ₋₃`, `χ₋₇` is `−1` | `decide +kernel` at all 58 levels; general statements not written |

What is still open in this file: N2 and N3 for all primes, i.e. Deuring's criterion for the two CM curves (and the same
for the three rational roots of rungs 2 and 3, and for the non-rational roots, the class polynomials `H15`, `H32`,
`H23`, `H31`, which have no Lean model here). The level sum of the traces is still not bounded by any of this.
