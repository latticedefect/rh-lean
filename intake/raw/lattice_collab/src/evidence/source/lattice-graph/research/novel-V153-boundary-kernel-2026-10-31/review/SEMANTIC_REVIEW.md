# Independent V153 semantic review

Reviewer `/root/v153_review` did not author or change the candidate. The rendered
review packet and exact frozen sources were inspected. Recovery independently
passed 39 manifests / 2806 captured unchanged files. The sole nonauthor
coordinator `/root/v153_coordinator` was active throughout review.

## Exact objects and quantifiers

`BoundaryIdentity.lean:12` defines `BoundaryConstraints b a` for arbitrary
`Fin 8 → R` vectors: three support zeros and twelve product equations. Neither
vector is initially restricted to a parametrized support. The necessity theorem
at line 231 and raw iff at line 282 assume `[Field K] [CharZero K]`, `b 4=0`,
`b 0≠0`, `b 2≠0`, and nothing about radial imbalance or transverse sum.

The operator is the preserved V152 `rawIdentityOperator b a v =
-fieldMul a (outer b v)`, where the actual V134 outer is the literal ordered
`star b (star h (star (octConj b) v))` and `h=e4`. `rawIdentitySym` is its
weighted adjoint sum, identified by the proved `rawIdentitySym_inner`.
The V138 `ScalarSymmetric` predicate quantifies one scalar before **every**
full-eight `v,z`, using the original weighted inner product
`diag(1,2,3,6,1,2,3,6)`. This is not an unproved identification with a sampled
matrix or an abstract surrogate.

The preserved `raw_constraints_of_scalar` derives every basis constraint from
that universal predicate using nondegeneracy in characteristic zero. V153 uses
only the first three equations of V152 `identity_constraint_certificate` to
force `a4=a5=a7=0`, cancelling nonzero constants times `b0*b2`. Its sixteen
explicit reduced-entry lemmas then force exactly the twelve products; the only
further variable cancelled is `b0`. In particular there is no cancellation of
alpha, transverseSum, or any remaining coordinate. Mixed-entry linear
combinations separate `a1*b3` and `a3*b1` without hidden strata assumptions.

Conversely, the eight `boundary_sym_i` lemmas are exact coordinate polynomial
identities from the original field/octavian tables and twelve hypotheses. They
hold over **every commutative ring**, including zero divisors. Function
extensionality over all eight indices gives the full raw symmetric operator and
its exact scalar `12*a6*b0*b2`. Thus alpha=0, U=0, simultaneous zeros and every
intersection are retained. The proof does not equate U=0 with coordinatewise
zero over arbitrary fields.

## Normalization and full field units

`BoundaryAdmission.lean:30` uses the proved actual V151 identity-label operator
identification. `scalar_smul_iff` needs the nonzero multiplier
`(normSq b)⁻¹`, explicitly supplied by `hq : normSq b≠0`. This is essential over
general characteristic-zero fields where nonzero vectors may have zero physical
quadratic form. The iff does not omit it. The scalar formula at line 41 needs
only the constraints and `b4=0`; totalized inverse gives a valid equality even at
q=0, without claiming invertibility or extending the iff there.

`BoundaryUnits.lean:15` proves all eight coordinates of
`fieldMul a (fieldConj a)` for `a=(x,u,z,w,0,0,y,0)`. The full V138 FieldUnit
predicate is that vector equals `(1,0,0,0,0,0,0,0)`. Its iff at line 34 extracts
the scalar norm equation and three independent cross equations, cancelling only
2 in characteristic zero; the reverse direction reconstructs the full vector.
The support equality at line 24 connects arbitrary a to this five-coordinate
form. `actual_boundary_fieldUnit_iff` combines the two iffs without introducing
an existence or factorability premise. The characteristic-zero field theorem
specializes directly to rational and real objects; no density or rational-to-real
claim is substituted.

The rational example proves q=18, alpha=0, U=1, the full constraints and unit
condition, actual normalized scalar 2/3, and a nonzero e3 coefficient that excludes
span(e0,e6). It illustrates the universal theorem and does not supply its proof.

## Dependency, report and successor scope

The original source snapshot is byte-identical to the preserved original
Octavians24 file. Literal star/field/norm bodies match their original integer
counterparts; prior cast bridges and object provenance remain unchanged.
The actual nonlibrary import closure is exactly the three new mathematical
modules and forty preserved source/object pairs. All forty pairs, including
Detection, are captured by V152's release; OuterWitness is not imported.

REPORT accurately states the theorem and exclusions. NEXT_TARGET preserves the
V144 balanced t=0 kernel and full two-equation unit locus. Its extra V144 hU is
entailed by balance and s≠0 in characteristic zero. The separately known b0=0
face is correctly retained as external/paper formalization debt. These checks
validate scope, not the mathematical completion of a successor.

The frozen root release verifier consumes source-matched author/reviewer audits,
fresh objects, preserved upstream pairs and complete incremental source inventory.
Its check-only mode checks frozen hashes and does not itself prove mathematics.
The prospective report review/release links become established when root records
the release. No source or report correction is required.

Factor sufficiency, b0=0/b2=0 completion, other Galois branches, original physical
lattice and prescribed shells, multiplicities and original weights, uniform
actual-height transfer, signed every-height control and the exact moving-height
RH implication remain outside this PASS. No quantitative RH supplier is supplied.
