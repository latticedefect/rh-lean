# Independent V145 semantic review

Reviewer `/root/v145_review` did not author any candidate mathematical source.
Reviewed freeze SHA256:
`29a816aaf38568dcd36062c7d98ae12d91e5fa2ed4e3fee079748a1d3431c2de`.
All seven mathematical modules were read in full, together with the exact
original definitions and substantive supplier statements described below.

## Actual endpoints and hypotheses

`IdentityReturn.lean:110` and `:209`,
`DesertOctavian.V145.actual_s_boundary_return_law` and
`DesertOctavian.V145.actual_t_boundary_return_law`, begin with arbitrary
rational outer coordinates and an arbitrary rational eight-coordinate
multiplier. Their only substantive premises are the corresponding balance
equation, a nonzero active outer coordinate, `ScalarSymmetric` for the actual
identity operator over Q, and the full `FieldUnit` predicate. They do not assume
an axis shape, rational represented factor, mesh, minimum, primitive labels,
or any desired bound. One extracted integer label tuple covers every real
`i,j` with `i ≠ 0`; it is outside the universal real-pair quantifiers.

The claimed predicate is exactly the original ordered representation
`(normSq i)⁻¹ • star j (star i v) = identityOperator ... v` for every real `v`,
together with **both** `InOriginalLattice i` and `InOriginalLattice j`.
The right side is existence of signed integer mesh labels for both literal
factors. No absolute value of N, antipodal identification, factor-order
quotient, averaging, restriction to rational i/j, or supplied finite cut occurs.
Only zero input is excluded, as required by normalization.

`V143.identityOperator` is the normalized negative field-product inverse
numerator, `(normSq b)⁻¹ • (-fieldMul a (outer b v))`. `V138.ScalarSymmetric`
retains an existential scalar in the weighted adjoint equation for every
pair of vectors. `V138.FieldUnit` is the full vector equality
`fieldMul a (fieldConj a) = ![1,0,0,0,0,0,0,0]`; it is not the scalar
coefficient alone. The distinct octavian and field products remain separate.

## Original lattice and physical norm

`V135.InOriginalLattice` is `∃ z : VecZ, physicalVec (latticeVec z) = v`.
`physicalVec` applies the original scale 1/12, and `latticeVec` uses the
immutable `Generations.octB` rows. `normSq` has the physical weights
`(1,2,3,6,1,2,3,6)`, not the separate field norm polynomial.

`IdentityLattice.lean:15,46` directly unfold these definitions and prove both
directions for the new S carrier `{e0,e1,e5,e7}` and T carrier
`{e1,e2,e4,e5}`. The necessary and sufficient real-coordinate conditions are
respectively `(a,2b,2c,d+b+c) ∈ Z⁴` and `(2a,2b,b+c,a+d) ∈ Z⁴`.
They construct integer coefficient witnesses and extract integer labels from
all eight original coordinates. No carrier correspondence from V139/V140 is
assumed. The e7 reflection on S and `{e2,e4}` reflection on T are proved
bidirectionally at lines 80 and 88 before being used for the forced output.

`IdentityPrimitiveLattice` establishes the exact primitive coordinates,
positive physical norm forms, and complete plane predicates. On S, Bezout
first derives half-integral real coordinates. Exhaustive parity logic then
permits precisely integer pairs or simultaneous odd half labels when both
leading axis labels are even. On T, independent Bezout identities yield the
integer grid directly. The partial-conjugation lattice equivalences retain
the full plane and establish the required output reflection.

## Rational extraction and all-real represented pairs

`IdentityNormalization.lean:54,133` invoke the V144 kernel and unit-label
theorems **over Q**. Their shared-field rank-one supplier covers every pivot;
no real factorization is later asserted rational and no square root is chosen.
Balance and the active-coordinate premise derive `u²+w² ≠ 0`.
The linear right-factor coordinates `(u q0-w q1,u q1+w q0)` are proved
nonzero as a pair without dividing by either u or w.

The rational primitive-pair theorem includes both coordinate axes and a
signed nonzero rational scale. V145 applies it to `(p0,-p1)` on S,
`(2p1,p1-p0)` on T, and `(2X,X+Y)` for Q. Thus all individual zero labels,
axis signs, half coordinates, and arbitrary rational outer scales survive.
The scales occur in `c=(-1/t)rz` or `c=(1/s)rz`. The proof derives
`c²FG=1`, obtains a signed reduced `N/d=cF`, derives `Fd²=GN²`, and casts
the exact actual operator identity to R. Primitive content and reduced balance
are conclusions of these intended-object proofs.

`IdentityPairs.lean:81,112` apply the reviewed V144
`scaled_product_pair_iff`, whose necessity comes from the actual defect/Gram
factorization law. The two primitive axes have positive norms and disjoint
support, giving positive Gram determinant; there is no unexamined scalar
exception. Exact output multiplication and `cG=d/N` establish

    i = l P + k Q,
    j = (d k/N) bar(P) + (N l/d) Q.

Both directions hold for every real i/j, not merely constructed examples.
The norm/isometry statements and real coordinate uniqueness/nonzero lemmas
are also checked. Conjugation acts on P only in the displayed output, with
the original parentheses and all signs retained.

## Arithmetic mesh and intrinsic minimum

`IdentityArithmetic` proves parity from the **new** forms
`F_S=A²+6C²`, `F_T=A²-AC+C²`, `G=B²-2BD+2D²`.
Primitive S and Q norms are not divisible by four; primitive T norm is odd.
Reduced balance and coprimality force N and d odd. For S it additionally
identifies both leading-label parities and proves glue iff F is even.
No old carrier parity theorem is substituted here.

Only after these new predicate identifications does `IdentityMesh:20,44`
apply V140's generic integral/half-grid reciprocal-swap arithmetic. Those
supplier statements concern arbitrary real l/k and signed coprime N,d, with
oddness explicitly required by the half-grid theorem. Their proofs do not
identify the new carrier with an old one. The resulting S mesh is
`(l,k)=(dm,Nn)` for odd F and `(d(m+n)/2,N(m-n)/2)` for even F; T is
`(dm,Nn)`. Both input and output membership are retained throughout.

The carrier-independent reduced-balance/lcm theorem has explicit positive
integer F,G, signed nonzero N and positive d hypotheses, all derived here.
It gives `lcm(F,G)=Fd²=GN²`. Direct physical norm calculations and the
signed swap identity prove equal input/output norms `H(m²+n²)`, with
H=lcm or half-lcm for S and H=lcm for T. New residue proofs show H is
a positive odd integer, including S's half-lcm branch.

`complete_mesh_return_minimum` uses the entire biconditional, not just mesh
sufficiency. The `(1,0)` pair has norm H>0, hence nonzero input, and attains
H with its original-lattice forced output. Any nonzero returned pair has
nonzero integer labels and therefore `m²+n² ≥ 1`. The resulting
`V139.IsReturnMinimum` is the existing positive, attained minimum over all
original-lattice represented pairs of the specified operator. Its named,
audited `return_minimum_unique` supplier makes the value intrinsic to the
actual operator/lattice regardless of normalization. No new uniqueness
axiom or minimality premise is introduced.

## Evidence and exact limits

The fresh offline default-limit Lean 4.28.0 build, exact declaration inventory,
transitive axiom output, object matching, imported closure and source
preservation are separately recorded in `REVIEW_VALIDATION.json`. Only
`propext`, `Classical.choice`, and `Quot.sound` occur. All 89 public, 12 private,
51 generated mathematical declarations and 32 named suppliers are covered;
Inventory/Audit command implementation auxiliaries are instrumentation.

The 55 preserved supplier source/object pairs contain 39 actually imported
project modules and 16 unused entries; the mathematical closure has 46 modules
including the seven new ones. Every module resolves to its source-matched
object using the frozen wrapper's effective lookup order. Standard Lean/mathlib
infrastructure is pinned to the recorded image and package revision.

`paper_check.py/json` separately replays the discovery certificate, independently
checks its source-derived rational matrix identities, reconstruction/extraction,
reflections, complete modulo-four kernels, and complete primitive modulo-two
glue classification. The paper mesh/minimum argument agrees with the sources.
These checks remain paper/exact_external and are not Lean premises.

This review advances only the two rational identity-boundary paired return and
minimum obligations. Real irrational outer/multiplier arithmetic, remaining
Galois components, full-profile converse, complete original-weight coverage,
uniform transfer, the signed every-height bound, and the exact moving-height
RH implication are not established here. The outer coordinate t is not
analytic height. No existing actual-height result is weakened or replaced.
