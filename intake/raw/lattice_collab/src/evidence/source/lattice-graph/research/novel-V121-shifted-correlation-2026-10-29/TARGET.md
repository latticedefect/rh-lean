# V121: the full shifted root correlation

Continue the project's subdimension descent at all positive root degrees,
including 2,4,8,16,24. V120 is verified and immutable. Its full outside-root
average, actual residue fibers, unshifted bilinear identity and real
central-cut coefficients are inputs, not new claims.

## Exact formal target

Let F_e be the existing `partialRootMember D d N (s/d) e`. The shift adds
one modulo d at every coordinate. Prove, for d>0, natural N and complex s,

    sum_e F_e F_(e+1)
      = d^|D| sum_{1<=k<=N*N} rootCutCoefficient D d N k * k^(-s).

Then divide by the nonzero normalization. For N=M^d, sharpen the outer
cutoff to M^2. Both factor cuts, outside-D divisibility conditions and the
height s=1/2+it must remain exact. The coefficient is the existing V120
object, not an abstract sequence chosen to make the theorem true.

The correlation is bilinear, not Hermitian. Shifted character multiplication
first supplies the color of the second factor; use an actual swap identity
to match the first-factor convention. Factorization divisibility must yield
the unique positive integer k with a*b=k^d. No new conjectural input is
permitted in this identification.

## Parallel discovery

Investigate whether the exact cutoff boundary has an independent constraint
that retains original Mangoldt weights, every prime power, composites and
taper. Test cross-level combinations and their boundary corrections. Do not
repeat negative-prime examples or formal recovery of Lambda as an inequality.
External exact calculations guide discovery; completed claims require Lean.

## Ownership

- Non-authoring coordinator: dependency/scope checks and four continuity files.
- Formalizer: `ShiftedCharacters.lean`, `ShiftedCorrelation.lean`.
- Root: `PairRegrouping.lean`, `FullCorrelation.lean`, release and map.
- Discovery worker: `discovery/`; independent mathematical reviews cross roles.

Fresh default-limit Lean build, named transitive axiom audit, source hashes
and independent review are required before the map marks this arrow proved.
The map remains minimal and retains its dependency graph. This identity
alone does not close the signed inequality, uniform transfer or RH bridge.
