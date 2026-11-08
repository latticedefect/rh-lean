# The zero-coordinate identity law

This bundle formalizes discovery from the actual octavian and field tables.
The [independent review](review/REVIEW.md) and [release validation](VALIDATION.json)
record verification at the scope below. The symbolic calculations are discovery
certificates, not assumptions in the Lean proofs.

For arbitrary full-eight outer b and multiplier a over a characteristic-zero
field, assume b2=b4=0,b0≠0,q(b)≠0. The actual normalized V151 identity-Galois
operator has scalar symmetric part exactly when all these products vanish:

    i in {1,7}: ai*b1=ai*b3=ai*b5=ai*b6=0;
    i in {2,4}: ai*alpha=ai*b3=ai*b6=ai*b7=0;
    i in {3,5}: ai*alpha=ai*b1=ai*b5=ai*b7=0.

Here alpha is the original radialImbalance; a0,a6 are unrestricted. Every
remaining coordinate and zero intersection is retained. No outer balance,
selected multiplier support or positivity premise is added.

The new mechanism is exact. With P=b1²+b5², Q=2b3²+b6² and
R=alpha²+24b0²b7², the original physical norm satisfies

    q(b)² = R + 8b0²P + 12b0²Q.

The twelve initial coupled equations yield the twenty-four product equations
by polynomial identities and cancellation of nonzero q². The same mechanism
forces every product between distinct multiplier groups {1,7},{2,4},{3,5}
to vanish. Thus only one optional group can have nonzero coordinates in a single
admitted multiplier. This concerns its coordinates; both external history signs,
orders, parentheses and multiplicities remain retained.

The raw symmetric operator has trace zero for every multiplier on b2=b4=0,
without b0 or q assumptions. Every admitted raw and normalized operator has
zero symmetric part. The raw twelve-equation iff needs b0≠0 but no q premise;
its converse is polynomial over every commutative ring. The normalized iff
keeps q≠0 explicit. These scopes are distinct.

On the complete product kernel, full FieldUnit is exactly

    q(a)=1,
    a0*a1+3*a6*a7=0,
    a0*a2+a4*a6=0,
    a0*a3+a5*a6=0.

This uses all eight coordinates of the original field product. The simplification
of its cross terms uses the proved cross-group exclusion, beyond the existing
field-modulus formula. It retains all rational and real units without asserting
a parametrization of rational conic points.

Two rational witnesses have full field units and actual scalar-adjoint admission:

- b=(3,0,0,1,0,0,1,0), q=18, alpha=0; a=(1/3,0,0,0,0,2/3,0,0).
- b=(1,0,0,0,0,0,0,1), q=7, alpha=−5; a=(5/7,0,0,0,0,0,0,2/7).

Their nonzero a5 or a7 is proved to exclude the generic span{e0,e6}.
The universal iff supplies completeness; the examples establish nonemptiness.
The V144 balanced overlap remains preserved.

Sources: [raw kernel and trace](formalization/ZeroCoordinate.lean),
[norm identity and decoupling](formalization/ZeroDecoupling.lean),
[actual admission, full units and witnesses](formalization/ZeroAdmission.lean).
The [discovery report](discovery/DISCOVERY.md) retains its separately labelled
paper/external classification table and exact replay evidence.

The integrated author build is clean at default limits in pinned Lean 4.28.0:
five fresh objects and 150 distinct named axiom audits (36 public, 63 private,
20 generated, 31 upstream suppliers), using only standard permitted axioms.
Independent review remains the release gate.

The known b0=b4=0 full-face theorem still needs Lean; the entire b4=0 hyperplane
is not yet integrated. Other Galois branches, factor sufficiency, original-lattice
and prescribed-shell intersections, multiplicities and original weighted coverage
remain distinct. Uniform actual H−G transfer, independent signed control and
exact growing-height implication to RH remain open.
