# V208: mmp and common nontrivial-sign coprime support

Author candidate; full Lean build, complete transitive axiom audit and fresh
independent review are required before acceptance.

For prime p distinct from 2 and 3, n=p^e>=5, any m>=1 coprime n, and actual
complete original ShellIndex n/m lifts i,j, retain an original coefficient
witness latticeVec c=i.1 with some c_k not divisible by p. The endpoint
`DesertOctavian.V208.actual_mmp_primitive_coprime_obstruction` states that full
`V205.linkedTransport ... n m false false` forces `V206.knownPlane` on physical
i: one of (0,7),(3,6),(1,5),(2,4). The literal physical scale is k/12.
Partner primitivity and prime-power partner norm are not assumptions.

`actual_nontrivial_primitive_coprime_obstruction` combines the new mmp result
with accepted V206 mpm and V207 pmm. It quantifies over both sign Booleans
with the explicit premise `s2=false ∨ s3=false`. This covers exactly the three
nontrivial linked patterns; it excludes the all-positive true,true pattern.
The existing results are credited, not rederived.

## Exact mechanism

V205 gives the mmp cuts A={0,1,5,7} and B={2,3,4,6}. The new literal
cm6 polarized entry(0,3) equals +normSq on A and -normSq on B. Positivity
excludes opposite-cut partners. Accepted negative cm2 entry identities give
all four negated crossproducts between the two constituent planes.

On A, the integer split z=(x0,2x7,2x1+2x5,2x1-2x5) satisfies

    4q = 4z0²+6z1²+z2²+z3².

These coordinates recover twice every original coefficient. On B,
z=(3x2+x4,x4-3x2,2x6+4x3,2x6-2x3) satisfies

    12q = 4(z0²+z0*z1+z1²)+3z2²+6z3²
        = 3z0²+(z0+2z1)²+3z2²+6z3²
        = (2z0+z1)²+3z1²+3z2²+6z3².

These coordinates recover six times every original coefficient. Thus A
requires p!=2 for the p-unit supplier; B requires p!=2,3. Every split
coordinate square is <=4q on both cuts. No coordinate/sign permutation of
the original octB lattice is assumed.

Coprimality cancels the partner norm from the integer crossproduct equations.
Original p-local primitivity supplies one split coordinate not divisible by p.
V206 prime-power divisibility forces the opposite block divisible by n;
the square bound and n>=5 force that block to vanish. Exact linear equations
give the existing four-plane predicate. All branches and zero coordinates
are included. Excluded primes are outside the proof, not counterexamples.

## Evidence and boundary

Three owned mathematical modules plus Audit and ten V205/V206/V207 suppliers
are freshly built (14 targets). The checker verifies 26 immutable pins and
251 baseline identities. The audit attributes every constant to its defining
module, including private/generated declarations regardless of name prefix.
Exact CM/lattice certificates guide discovery; none is a Lean premise.
CM-only opposite-cut rank is11 and becomes12 after the norm row; the Lean
real exclusion instead uses the cm6 norm-sign identity and positivity.

This is necessary coordinate support only. It supplies no support-sufficiency
or identity-profile corollary, all-positive fiber classification, excluded-prime
or imprimitive classification, complete carrier-weighted signed law or RH
implication. Actual height and V200 transfer remain proved. The independent
signed bound and exact moving-height RH implication remain separate.
