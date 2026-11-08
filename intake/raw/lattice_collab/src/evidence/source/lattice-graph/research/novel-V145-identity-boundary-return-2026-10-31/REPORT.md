# Exact identity-boundary return

V145 completes the paired original-lattice arithmetic for V144's two identity
boundaries. The endpoints are `actual_s_boundary_return_law` and
`actual_t_boundary_return_law` in [IdentityReturn](formalization/IdentityReturn.lean).
They start with arbitrary rational balanced outer data, nonzero active outer
coordinate, scalar symmetry of the actual identity operator, and its full
field-unit multiplier. Primitive labels, the complete return mesh, physical
norms and an attained positive odd minimum are conclusions.

For independent primitive integer pairs `(A,C)` and `(B,D)`, put

    S: P=A e0+C e7,                  F=A²+6C²;
    T: P=(A/2)e2+(C−A/2)e4,         F=A²−AC+C²;
    Q=(B/2)e1+(D−B/2)e5,            G=B²−2BD+2D².

Rational normalization produces a signed nonzero integer N and positive d,
with gcd(N,d)=1 and Fd²=GN². The actual operator equals
`c L_bar(P) L_Q`, with c²FG=1 and cF=N/d. Every real represented pair has

    i=lP+kQ,
    j=(dk/N)bar(P)+(Nl/d)Q.

Both factors must belong to the **original octB/12 lattice**. Its exact
carrier equations and partial reflections are proved directly in
[IdentityLattice](formalization/IdentityLattice.lean), without importing the
different carriers from V139 or V140. All zero labels, negative N, outer
scales, factor order and forced output are retained.

The complete paired return is:

| Boundary | Coordinates l,k | Common norm coefficient H |
| --- | --- | --- |
| S, F odd | dm, Nn | lcm(F,G) |
| S, F even | d(m+n)/2, N(m−n)/2 | lcm(F,G)/2 |
| T | dm, Nn | lcm(F,G) |

Here m,n range over all integers. Both physical norms are exactly
`H(m²+n²)`. The primitive arithmetic forces N,d odd and makes H a positive
odd integer in every row. The mesh includes zero coordinates and both signs;
only the zero input is excluded from the represented-return predicate.
The pair m=1,n=0 attains H, and every nonzero returned pair has norm at least H.
Thus H satisfies the existing `V139.IsReturnMinimum` for the actual operator;
its established uniqueness makes the minimum independent of normalization.

The S half-integer case is forced by its carrier's parity coupling. The T
carrier has independent integer coordinates. Generic V139/V140 denominator,
swap and lcm lemmas are used only after these new carrier hypotheses are
proved. The field norm and the physical quadratic norm `normSq` remain
distinct throughout.

The [discovery report](discovery/DISCOVERY.md) and exact inverse/residue
certificate guided the proof and remain paper/external evidence; neither is
a Lean premise. The proof uses no sampled, statistical or average assertion.

[Author audit](formalization/AUTHOR_VALIDATION.json),
[independent review](review/REVIEW.md), and [release validation](VALIDATION.json)
record the source-matched default-limit builds, complete public/private/generated
transitive axiom inventory and preservation checks. Only the standard permitted
axioms `propext`, `Classical.choice` and `Quot.sound` are allowed. Author
compilation alone is a candidate until the independent review passes.

This closes these two boundary return/minimum obligations. It does not prove
the remaining Galois components, the full-profile-to-semilinear converse,
complete original-weight coverage, uniform H−G transfer, the signed every-height
bound, or the exact moving-height implication to RH. The proved actual-height
connection is preserved. [Next discovery screen](NEXT_TARGET.md).
