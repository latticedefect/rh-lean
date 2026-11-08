# V139 independent semantic assessment

Reviewer: `/root/v139_review`, not a mathematical author. The completed fresh
build, final frozen hashes and scoped PASS are recorded in REVIEW.md and
REVIEW_VALIDATION.json.

## Intended objects and hypotheses

The endpoint is `actual_boundary_return_law`. It starts with arbitrary rational
`u,t,w,a`, balance `t²=2(u²+w²)`, `u²+w²≠0`, the actual weighted
`ScalarSymmetric` condition and the full `FieldUnit` equation. These are the
admitted s=0 boundary objects. Primitive axes, reduced ratio, rank-one
factorization and arithmetic balance are conclusions, not assumptions hiding
the mesh. The actual operator acts after coordinatewise rational-to-real cast.
The conclusion quantifies over all real vectors `i,j`, explicitly requiring
`i≠0`; it does not first assume rational i,j or a chosen plane.

The condition over arbitrary rational outer coordinates includes the original
half-integral u,w cases. It neither asserts that every rational balanced outer
is in the original lattice nor that every pair of primitive axes is admitted.
An original-lattice outer remains a permitted specialization. There is no
integer-only u,w restriction. t is an outer coordinate, not analytic height.

## Exact lattice and complete represented plane

`InOriginalLattice` is exactly existence of integer coefficients through
`physicalVec (latticeVec c)`, with the preserved `Generations.octB` and scale
1/12. `boundary_slice_lattice_iff` proves both directions for support
e2,e3,e4,e6. It keeps the coupled tests `2X`, `X+Z`, `3Y`, `2Y+W` integral;
there is no substitute orthonormal lattice. Primitive P and Q therefore have
integer-coordinate labels `(A,C)` and `(B,D)` and norms
F=A²−AC+C², G=2B²−4BD+3D². Integer Bézout proves that scaling either
primitive axis lies in the original lattice exactly for integer scale, even
when the scale was initially real. Disjoint support gives the joint Z² law.

`actual_boundary_factorization` uses the unchanged V138 actual kernel theorem
and full field-unit cross equation, then the four-pivot rank-one theorem.
The all-zero matrix is covered algebraically and excluded by the unit equation;
no individual label is assumed nonzero. `boundary_operator_factor` proves the
literal normalized operator `(t/2)L_P L_Q`, with actual star order retained.

The complete real represented-plane iff uses V133's positive-Gram plane
theorem. Positivity follows from the unit normalization and the actual weighted
norm, not an independent plane premise. V134's normalized representation
and forced-output theorems supply completeness. The forced output is exactly
`(t/2)(k q(Q)P − l q(P)Q)`. Field c_K and octavian conjugation remain distinct.
The auxiliary rational coefficient theorem is valid at all nonzero axis
patches; the final real theorem does not depend on assuming its conclusion.

## Arithmetic, orientation and intrinsic minimum

`actual_boundary_primitive_normalization` extracts signed rational axis scales
from every nonzero rational factor and derives a rational c with c²FG=1.
The reduced ratio is r=cF=N/d, with N≠0, d>0 and gcd(N,d)=1. It derives
Fd²=GN² rather than leaving it as an actual-object supplier. Negative N is
retained. The signed-coordinate convention is equivalent to the discovery
paper's |N| convention by changing the second integer label's sign.

`primitive_lattice_return_iff` applies both input and output lattice conditions
to the complete real represented pair. It proves exactly
`i=d m P0+N n Q0`, `j=d n P0−N m Q0`, for integers m,n. The generic
denominator theorem allows signed denominators where needed. Reduced
coprimality and Fd²=GN² force the common coefficient to lcm(F,G), so both
norms are exactly lcm(F,G)(m²+n²). `primitive_return_minimum` proves positivity,
attainment by an actual nonzero represented lattice pair, and the lower bound
over the complete pair set. `return_minimum_unique` makes this coefficient
intrinsic to the operator and original lattice. `plane_rescaling` separately
retains the literal multiplier and input/output under reciprocal factor
rescaling. Combined with the complete iff, the physical return set is
independent of selected factorization, pivot or primitive orientation.

## Separate paper/external evidence and limits

The universal discovery argument is sound at paper scope: rational content is
the positive generator of a rank-one rational Z-module, Bézout removes real
coefficient denominators, reduced squares give the lcm, and normalized axes
give the primitive binary norm forms. Rank-one factorizations differ by a
nonzero rational scale, preserving content-normalized geometry. The paper's
index, joint primitivity, exactly four minimizers, and odd-C corollary are not
claimed as new Lean endpoints. The joint primitivity proof correctly scales
both represented factors together and uses completeness of the mesh.

`paper_check.py` reproduces the frozen symbolic certificate byte for byte and
then independently parses original starZ for Fraction arithmetic regressions.
It checks both signs of t and N, original coefficient integrality, forced
output order, equal norm, minimum generators, half-generator exclusion and
joint gcd in eight selected cases. These finite checks are external evidence,
not a universal Lean proof. No t=0 correspondence, full-profile converse,
count, source(2,3) calibration, transfer, signed estimate or RH implication is
established by this release.
