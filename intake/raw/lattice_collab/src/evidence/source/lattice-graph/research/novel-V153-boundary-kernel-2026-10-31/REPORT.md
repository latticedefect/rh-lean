# Complete identity boundary equations

This formalizes the already discovered V152 boundary law.
The [independent review](review/REVIEW.md) and [release validation](VALIDATION.json)
record verification at precisely the scope below.

Let b and a have all eight coordinates over a characteristic-zero field,
with b4=0, b0≠0, b2≠0 and q(b)≠0. For the actual normalized identity-Galois
operator B=V151.admissionOperator(b,a,true,true,true), the theorem states
that B has scalar symmetric part exactly when

    a4=a5=a7=0,
    a1*b1=a1*b3=a1*b5=a1*b6=0,
    a2*alpha=a2*b3=a2*b6=a2*b7=0,
    a3*alpha=a3*b1=a3*b5=a3*b7=0,

where alpha=V134.radialImbalance(b). These equations retain alpha=0,
transverseSum=0 and all their intersections. They impose no divisions by
alpha, transverseSum or individual remaining coordinates. Necessity uses only
the stated b0,b2 nonzero assumptions. Raw sufficiency holds over any commutative
ring; normalization keeps q(b)≠0 explicit in the iff.

Writing a=(x,u,z,w,0,0,y,0), the full field-unit condition is exactly

    x²+2u²+3z²+6w²+3y²=1,
    xu+3zw=0,   xz+2uw=0,   xw+uz=0.

The exact symmetric scalar is 12*a6*b0*b2/q(b). This is an equality with the
physical weighted inner product, retaining the original field/octavian tables
and literal operator order. Full FieldUnit uses all eight product coordinates.

The saved rational boundary example is b=(3,0,1,1,0,0,0,0) and
 a=(0,0,0,1/3,0,0,1/3,0). It has q(b)=18, alpha=0,
transverseSum=1 and scalar 2/3. Its nonzero e3 coordinate puts it outside the
generic span{e0,e6}. The universal theorem, not this example, supplies coverage
of the stated boundary.

Sources: [kernel](formalization/BoundaryIdentity.lean),
[full unit equations](formalization/BoundaryUnits.lean),
[actual normalized theorem and witness](formalization/BoundaryAdmission.lean).

The b2=0 face, other Galois branches, arbitrary-outer factor sufficiency,
original-lattice and prescribed-shell intersections, multiplicities and
original weighted coverage remain separate. Uniform actual H−G transfer,
independent signed control and exact growing-height implication to RH remain
open. These structural equations do not supply a signed estimate.

The fresh pinned Lean 4.28 build uses default limits and checks 20 public,
26 private, 11 generated and 27 named supplier declarations: 84 distinct
standard-only axiom audits. All 40 preserved source/object dependency pairs
are hash-matched. Computations are not used as universal proof premises.
