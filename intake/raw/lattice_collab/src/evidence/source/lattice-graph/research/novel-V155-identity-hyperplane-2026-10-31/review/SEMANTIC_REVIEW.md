# Independent V155 semantic review

Reviewer `/root/v155_review` is not an author. Only this new review directory
was written. No frozen candidate or prior evidence needed repair. This PASS
is limited to the claims below; the independent machine evidence is separate
in `REVIEW_VALIDATION.json`.

## Actual objects and quantifiers

The actual outer map is literally
`V134.outer b v = star b (star h (star (octConj b) v))`, with h=e4.
The actual admission map is
`-(normSq b)⁻¹ • fieldMul a (V146.galoisMap e d k (outer b v))`.
All three Boolean signs are true in V155; their Galois action is identity.
The negative sign, order and parentheses are preserved. Octavian product
`star` and field product `fieldMul` remain distinct. `octConj` fixes only
coordinate 0; `fieldConj` fixes coordinates 0 through 3.

`weightedInner` has the original physical diagonal (1,2,3,6,1,2,3,6).
The `star`, `fieldMul` and `normSq` bodies were independently compared with
original `starZ`, `fieldZ` and `normZ`; they match literally. The original
source snapshot matches the legacy source byte for byte. The checked
provenance records preserve the cast bridges and earlier actual-object
identifications. No abstract matrix identification remains an assumption.

`ScalarSymmetric T` means there exists a single c such that the weighted
bilinear symmetric identity holds for every pair v,z. `FieldUnit a` is the
entire equality `fieldMul a (fieldConj a) = e0`. The named
`fieldModulus_coordinates` theorem identifies all eight coordinates of that
product with `(q,cm2,cm3,cm6,0,0,0,0)`; norm one alone is not a substitute.

The main V155 statements quantify arbitrary b,a : Fin 8 → K over every
characteristic-zero field. Their only outer hypotheses are b4=0 and q(b)≠0.
There is no prescribed support, balance, positivity, ordered-field assumption,
or nonzero radial imbalance or transverse sum. Thus all remaining zero
intersections are included, including over unordered characteristic-zero
fields. This scope includes rationals and reals but does not establish original
integer-lattice or prescribed-shell realization.

## Pure face

`PureOuter.lean:56` proves the full vector identity
`outer b v = -q(b) • star h v` over every commutative ring, assuming only
b0=b4=0. It expands eight literal coordinate rows; b2 is free and there is no
q or nonzero-outer premise. `raw_pure_operator` retains the raw negative sign,
so the two minus signs cancel. `actual_pure_operator` uses `inv_mul_cancel₀`
with the explicit q(b)≠0 hypothesis to obtain `fieldMul a (star h v)`.
This normalization is not asserted at q(b)=0.

`pure_scalar_iff` starts with an arbitrary eight-coordinate a, not a selected
four-coordinate multiplier. Its five original weighted basis tests are:

| Input pair | Symmetric expression |
| --- | --- |
| e0,e0 | -2a4 |
| e2,e2 | 6a4 |
| e0,e1 | -4a5 |
| e0,e6 | 6a2 |
| e0,e7 | 12a3 |

The right sides of the first two scalar identities are c and 3c. Subtraction
forces 12a4=0; the other three force a5=a2=a3=0. Characteristic zero justifies
the fixed coefficients. Conversely the direct polynomial identity
`pure_symmetric_formula` is zero for every v,z under exactly those four
coordinate zeros. This proves the complete support {0,1,6,7}, with scalar 0.
No basis sampling is used as a sufficiency argument.

`pure_fieldUnit_iff` uses the full field product and all modulus readers.
On this support q(a)=a0²+2a1²+3a6²+6a7² and the sole surviving cross condition
is a0a1+3a6a7=0; cm3 and cm6 vanish identically. This is the exact known
V152 paper face formalized here, not a newly discovered component. The
V152 historical phrase “nonzero b” does not weaken V155's explicit q(b)≠0
requirement over general characteristic-zero fields.

## Exhaustive hyperplane integration

`HyperplaneKernel` contains three mutually exclusive guards:

1. b0=0, with `PureSupport a` (b2 unrestricted).
2. b0≠0 and b2=0, with all 24 `V154.ZeroProducts b a`.
3. b0≠0 and b2≠0, with the three coordinate zeros and twelve products in
   `V153.BoundaryConstraints b a`.

The Lean proof splits exactly on b0=0 and then b2=0. Each imported iff is used
with its complete hypotheses. In particular V153's b2≠0 condition is supplied
only in case 3; V154's b0≠0 condition is supplied only in case 2. Both retain
q(b)≠0 and b4=0. No individual remaining coordinate is divided out.
The reverse direction invokes each actual iff, not merely a necessary
coefficient system.

The V154 products pair {a1,a7} with {b1,b3,b5,b6}, {a2,a4} with
{alpha,b3,b6,b7}, and {a3,a5} with {alpha,b1,b5,b7}; alpha is the actual
`radialImbalance`. Its `products_cross` supplier has b2=b4=0,q≠0 and needs
neither positivity nor b0≠0. The imported source and preserved review confirm
its twelve cross exclusions via the norm identity. V153 retains a4=a5=a7=0
and all alpha/transverse zero intersections. These preserved results are reused
without claiming their discovery or rebuilding unchanged releases.

`hyperplane_cross` proves exactly a4a5=a5a7=a4a7=0. PureSupport and
BoundaryConstraints give the needed zeros directly. In the middle case the
proof selects the corresponding V154 cross exclusions, reversing multiplication
order where needed. The original modulus definitions are

    cm2 = 2a0a1+6a2a3+2a4a5+6a6a7,
    cm3 = 2a0a2+4a1a3+2a4a6+4a5a7,
    cm6 = 2a0a3+2a1a2+2a4a7+2a5a6.

Removing precisely those proved products gives the claimed common equations,
with every surviving coefficient retained. Cancelling the nonzero constant 2
then gives full FieldUnit iff q(a)=1 and

    a0a1+3a2a3+3a6a7=0,
    a0a2+2a1a3+a4a6=0,
    a0a3+a1a2+a5a6=0.

`actual_hyperplane_fieldUnit_iff` proves both directions for arbitrary a by
combining this law with the complete kernel iff. The desired support or unit
law is not hidden in a premise of the endpoint.

## Scalar and boundaries

`actual_hyperplane_symmetric_formula` proves, for every v,z on the complete
kernel, scalar c=12a6b0b2/q(b). The pure face gives zero because b0=0;
the V154 face gives zero because b2=0; case 3 invokes the exact V153 formula.
There is no FieldUnit premise. `actual_hyperplane_scalar_value` starts with
any scalar satisfying the universal bilinear identity, derives the kernel,
then evaluates the proved formula at e0,e0, whose physical inner product is 1.
This establishes uniqueness, including both zero faces.

The frozen report matches these statements. The next target is explicitly
deferred: support {0,2,4},b4≠0 with arbitrary full multiplier. The V152 fixed-e6
detector does not classify every exceptional identity outer; V155 makes no
such inference. No successor was launched.

Other outer components and seven Galois branches, equal-norm factor sufficiency,
original lattice/prescribed shells, complete source multiplicities and original
weights remain separate. Both history signs and provenance remain distinct;
coordinate identities do not authorize discarding them. Uniform actual-height
transfer, independent signed every-height control and exact growing-height RH
implication are still three open obligations.
