# V126: outer-factor extraction and quadratic congruences

2026-10-30. Fresh combined Lean build and independent reviews passed.
Scalar integrality (P), full calibration (T) and RH remain open in Lean.

## Universal Lean results

**Outer-factor extraction.** For actual positive coprime shell norms m,r,
if nine times the ordered(x,z) profile is integral on every physical lattice
input, then nine times the single outer-z profile is integral on every such
input. Testing at the actual lattice vector conj(x)⋆u gives

    F_(x,z)(conj(x)⋆u) = m^4 Q(R_z u).

The outer value has an integer numerator over r^4; coprimality removes the
remaining denominator. This is universal, not a finite factor test. It retains
which factor is outer. The collision corollary applies to every positive
return norm n coprime to m*r; both mixed source orders are included.
See [OuterFactor](formalization/OuterFactor.lean).

**Degree-eight divisibility becomes three quadratic congruences.** For integers
N,Q,C,E, define

    I = (3N²+Q²+2QE−2E²−C²)² − 2(3NQ−C(Q−2E))².

Lean proves:

- If 2|N, then 16|I exactly when 2 divides each of Q,C,E.
- If 3|N, then 81|I exactly when 3 divides each of Q,C,E.
- If 6|N, then 1296|I exactly when 6 divides each of Q,C,E.

Each statement is also specialized to the original latticeN,Q,C,E and
latticeFieldInteger. For those actual coordinates I=9fieldNormPoly. These
are exact universal integer equivalences with no empirical premise.
See [LocalCongruence](local-congruence/LocalCongruence.lean).
The explicit assembly of these suppliers with mixed-profile outputs remains
part of the next formalization; the new endpoint is not yet(P).

The two bundles contain 12 public theorems and one definition. The clean fresh
Lean 4.28 build under default limits has 36 axiom outputs covering 35 distinct
names, including all 13 new public declarations. Only propext, Classical.choice
and Quot.sound occur. Both author freezes and prior sources are preserved.
See [validation](VALIDATION.json) and [independent proof review](REVIEW-proof.md).

## New candidate route to (P)

The missing scalar theorem now has a complete candidate paper route supported
by small exact residue calculations. It avoids the proposed29million-path
canonical-shell enumeration.

In original lattice coefficients, the norm-two outer-factor condition modulo2
leaves only0 and e7. The explicit frame and norm then give16signed axes.
The norm-three condition modulo3 has7classes: zero and three signed lines.
For each of the eight axes, the transported norm-three test also has7classes.
The relevant classes force at least five zero coordinates modulo3 in the
integer frame D. All D coordinates have the parity of coefficient c1, and
ΣD²=8N. If c1 were odd, those five odd multiples of3 would giveΣD²≥45;
for norm3,ΣD²=24. Hence c1 must be even.

The mixed modulo2 calculation links that parity to scalar integrality:
for every passing nonzero-x residue pair in either order, the trace parity
is c1(z). Norm2 excludes the zero-x residue. This connects the3-adic/norm
restriction to the desired integer octavian scalar part.

These residue classifications, explicit-frame identities and their universal
assembly are **not Lean proofs yet**. The exact route, including the different
handling of the two orders, is in [structure/NOTE](structure/NOTE.md); review
is in [REVIEW-discovery](REVIEW-discovery.md). The frozen structural note's
outstanding 16/81 arithmetic item is superseded by LocalCongruence above.

The full-input2-adic test still permits odd trace:64nonzero-x residue pairs
per order. Thus a dyadic-only route fails even with all input residues.
The remaining arithmetic condition uses both primes and the actual norm bound.
A constant-multiplier quadratic-certificate attempt for the mod3 restrictions
only derived one constraint; do not repeat that unsuccessful shortcut.

## Next and scope

[Next proof](NEXT_PROOF.md): formalize the residue predicates and explicit
frame bounds over the actual coordinate model, then assemble(P). Afterwards,
reindex the complete signed source and match the literal calibration(T).
Keep both signs and factor labels: endpoint pairing does not preserve every
interior operation.

Uniform actual-height transfer, independent original-weight signed control
and the exact moving-height RH implication remain three separate obligations.
No statistic, cached shell count or external classification is a Lean premise.
