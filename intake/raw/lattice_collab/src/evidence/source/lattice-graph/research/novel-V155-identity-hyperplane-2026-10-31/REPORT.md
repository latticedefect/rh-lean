# Complete identity admission on the outer hyperplane

For every characteristic-zero field and arbitrary eight-coordinate outer b and
multiplier a, assume only b4=0 and q(b)≠0. The actual V151 identity-Galois
operator has scalar symmetric part exactly on the following complete kernel:

| Outer case | Exact multiplier condition |
| --- | --- |
| b0=0 | a2=a3=a4=a5=0. |
| b0≠0, b2=0 | All 24 V154 product equations. |
| b0≠0, b2≠0 | All V153 boundary constraints, including its three coordinate zeros and twelve product equations. |

The conditions are recorded literally in `HyperplaneKernel`; no initial
multiplier support, balance, positivity or nonzero radial imbalance is assumed.
The cases exhaust b4=0, including every remaining coordinate intersection.

The previously derived b0=b4=0 face is now formalized from the actual tables:

    outer(b,v) = -q(b) · (e4 ⋆ v),
    admission(b,a,v) = fieldMul(a,e4 ⋆ v).

The outer identity holds over every commutative ring, including zero. The
normalized identity keeps q(b)≠0. Necessity quantifies all eight coordinates
before five exact bilinear basis tests force a2=a3=a4=a5=0. Full FieldUnit on
this face is q(a)=1 and a0*a1+3*a6*a7=0, with
q(a)=a0²+2a1²+3a6²+6a7². This is formalization of the recorded V152 derivation,
not a claim of new discovery.

Across the full hyperplane kernel, three common products vanish:

    a4*a5 = a5*a7 = a4*a7 = 0.

Consequently the full eight-coordinate field-unit equation has one common form:

    q(a)=1,
    a0*a1+3*a2*a3+3*a6*a7=0,
    a0*a2+2*a1*a3+a4*a6=0,
    a0*a3+a1*a2+a5*a6=0.

The same exact symmetric scalar applies to every case:

    c = 12*a6*b0*b2/q(b).

Both zero faces therefore have c=0. The scalar formula is a universal bilinear
identity for every input pair; an additional theorem proves any scalar satisfying
that identity equals c. Neither FieldUnit nor sampled inputs are premises of
this scalar conclusion.

Sources: [remaining face](formalization/PureOuter.lean),
[complete integration](formalization/HyperplaneIdentity.lean).
[Independent review](review/REVIEW.md) and [release evidence](VALIDATION.json)
record the exact verified scope. All original table operations, negative sign,
order and parentheses are retained. Both external history signs, multiplicities
and arithmetic labels remain retained as separate data.

The integrated author build passes at default limits in pinned offline Lean
4.28.0: four fresh objects,20 public,22 private,7 generated and39 upstream
declarations give88 distinct standard-only audits. Independent review is the
release gate; the frozen evidence identifies the reviewed source bytes.

The result is the identity-Galois branch on b4=0. It does not classify b4≠0,
the other seven Galois branches, or equal-norm factor sufficiency. Original
lattice and prescribed-shell intersections, source multiplicities and original
weighted coverage still need their own proofs. Uniform actual-height H−G
transfer, independent signed every-height control and the exact growing-height
implication to RH remain three separate open obligations.
