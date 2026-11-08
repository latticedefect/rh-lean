# V156 independent semantic review

Reviewer: `/root/v156_review`, a fresh nonauthor. Mathematical sources and prior
releases were read only. This review owns only V156/review. The sole coordinator
remained separate; no proof worker or successor was launched.

**PASS at the stated Lean scope.** The theorem is a complete identity-Galois
admission classification on the stated slice and, after joining V155, on the
explicit known fixed-e6 locus. It is not factor existence or arbitrary-outer
classification. The exact declarations, kernel-module origins and source hashes
are reconstructed by `check_evidence.py` and frozen in REVIEW_VALIDATION.json.

## Original objects and order

ClockAlgebra's `star`, `fieldMul` and `normSq` definition bodies match respectively
`starZ`, `fieldZ` and `normZ` in the preserved OriginalOctavians24 snapshot and
original Generations/Octavians24.lean. The original snapshot bytes also match.
The metric is the original PB diagonal `(1,2,3,6,1,2,3,6)`; weightedInner is its
bilinear form. Octavian conjugation negates all seven nonreal octavian coordinates,
whereas fieldConj negates coordinates4–7. These two operations remain distinct.

V134.Shared defines `h=e4` and `outer b v = star b (star h (star (octConj b) v))`.
V151.CollisionExtraction defines admission as
`-(q(b)^-1) • fieldMul a (galoisMap e d k (outer b v))`.
All-true Galois labels give the identity by the actual V146 diagonal definition.
V152.admissionOperator_identity proves that the admission operator is q(b)^-1
 times `rawIdentityOperator=-fieldMul a (outer b ·)`. The minus sign and the order
`L_b L_e4 L_octConj(b)` are retained. V152.rawIdentitySym is the weighted symmetric
part, with rawIdentityConstraint indexed by output row and input column.
V154.actual_identity_scalar_iff_raw retains explicit q(b)≠0 when converting the
normalized classification to the raw one. ScalarSymmetric is the actual
existential bilinear scalar equality for every v,z, not a sampled basis predicate.

The replay uses the same original tables and ordering. An independent syntax
check verifies that its coefficient regex consumes all64 original terms of each
multiplication table with no unmatched term or duplicate input pair. It uses
`X=-M_a L_b L_e4 L_octConj(b)` and weighted adjoint `D^-1 Xᵀ D`. Its prefix is
byte-identical to V152's preserved model prefix. The Lean proof does not consume
its JSON or assume a Python calculation.

## Arbitrary multiplier necessity and every zero stratum

SliceKernel.lean:14–19 defines SliceOuter by b1=b3=b5=b6=b7=0, and SliceKernel as
V155.PureSupport(a) plus a7*b2*b0=0. PureSupport is exactly a2=a3=a4=a5=0.
The necessity theorem (line193) quantifies arbitrary full8 b,a over every field
with CharZero. Its only additional geometric guards are b4≠0 and normSq(b)≠0;
there is no multiplier support, unit, positivity, radial imbalance, alpha or
determinant premise in the input.

Seven private lemmas (lines27–69) expand the actual weighted-symmetric entries
and extract the seven displayed polynomial generators. Characteristic zero
justifies canceling the integer factors6,4,12,8,12,24,48. The independent helper
`slice_pair_vanish` (line177) is valid over every field. It proves polynomial
identities with left sides t*q²*x and q²*y, then cancels only t*q² and q².
Therefore s=0,r=0,s=r=0,alpha=0 and determinant-zero intersections are not removed.
The helper is applied separately to (a2,a4) and (a3,a5); the seventh coefficient
retains precisely a7*r*s=0. No branch assumes r*s≠0.

The eight private symmetric-row proofs (lines76–139) use only SliceOuter and
SliceKernel over a commutative ring. They yield `raw_slice_sym` and the full
bilinear `raw_slice_symmetric_formula` over every commutative ring. This supplies
sufficiency without a determinant inversion. The normalized iff follows through
the preserved V154 normalization lemma. A finite coefficient expansion is used
to prove universally quantified algebra, not to infer it from samples.

## Full unit and scalar

V138.FieldUnit is exactly `fieldMul a (fieldConj a)=e0`, all eight coordinates.
V155.pure_fieldUnit_iff, backed by the original modulus-coordinate product law,
proves on PureSupport that it is equivalent to q(a)=1 and
`a0*a1+3*a6*a7=0`. V155.pure_normSq expands q(a) into
`a0²+2*a1²+3*a6²+6*a7²`. SliceAdmission:20,25 applies this existing supplier to
the newly proved complete slice kernel; no norm-isometry substitute is used.
The other field-product coordinates vanish by the explicit support, not by
being omitted. All zero unit-coordinate intersections are retained.

The raw scalar is12*a6*b0*b2. SliceAdmission:38 normalizes it exactly by normSq(b)
and needs no FieldUnit premise. That formula even has every-field scope without
the nonzero guards (Lean's field inverse of zero is total); this does not extend
the normalized iff classification to q(b)=0. The classification and uniqueness
endpoints retain the intended characteristic-zero, b4≠0, q(b)≠0 hypotheses.
`actual_slice_scalar_value` (line50) derives the kernel from any proposed actual
bilinear scalar identity, then evaluates both identities at the original e0,
whose weighted squared norm is1. It concludes the unique scalar, with no unit
premise. When r*s=0 the scalar is zero and the a7 coordinate is not excluded;
when r*s≠0 the equation forces a7=0.

## Joining the known locus

KnownLocusKernel (SliceAdmission:7) is the disjoint guarded union of b4=0 with
V155.HyperplaneKernel, and b4≠0 with SliceKernel. The actual union theorem at
line61 explicitly assumes V152.Extra6Support and q(b)≠0. Extra6Support consists
of b4 times each of coordinates1,3,5,6,7 being zero. The preserved proved
support_iff_hyperplane_or_slice gives the exhaustive split. The b4=0 branch uses
V155; its complement gives SliceOuter, and hence the new theorem applies.

`known_locus_fieldUnit_iff` uses the established V155 norm-plus-three-cross unit
system in both branches; on SliceKernel that system simplifies exactly to the
single surviving cross equation. The full admission endpoint (line81) and
symmetric/unique scalar endpoints (lines93,104) retain the explicit known-locus
premise. There is no assertion that this fixed-e6 detector contains every outer
admitting some multiplier. No other Galois label is classified.

## Evidence and release prose

Fresh pinned offline Docker Lean4.28.0 compilation is clean at default limits.
All four objects match the author. The inventory uses actual module origins,
not a namespace filter: all18 public,16 private and4 generated constants are
covered. In particular `DesertOctavian.V155.HyperplaneUnitEquations.eq_1` was
generated in SliceAdmission and is audited. Together with35 named suppliers,
there are73 distinct transitive audits,107 raw outputs, and only propext,
Classical.choice,Quot.sound. The exact48 imported source/object pairs match the
preserved V155 release and resolve in the wrapper's lookup order without
shadowing. The extra KernelAudit source is instrumentation only; all five new
Lean files are accounted for. All7416 prior research and53 Prime paths match.

The sibling review copy of discovery/replay.py is byte-identical. Its fresh
CERTIFICATE and ROWS are byte-identical to the frozen originals:37 checks and
1094 polynomial entries. The four rational examples and physical-isometry
regressions remain exact_external; their finite verification is not promoted
to universal Lean proof. Candidate, author, kernel and discovery freezes match.

REPORT.md accurately describes the Lean scope and its pending independent
release gate. NEXT_TARGET.md asks for rational ordered-factor realization,
which is separate: V151 supplies necessary admission and V156 classifies it on
this slice. The order `(L_j L_i)/q(i)=M_a A_b^-1` agrees with the preserved
admission operator and retains equal positive rational factor norms. Its
reference to the V134 rational conic exclusion is verified at discovery/
DISCOVERY.md lines122–136: the primitive mod3 descent is prior paper evidence,
not a new V156 theorem. No new factor task was executed here.

Root verify.py requires the independent clean build, exact named audit equality,
matching objects, preserved source/object pairs and complete source accounting
before `--record`. `--check-only` thereafter checks frozen hashes; it is not
itself semantic or kernel verification. The release flags leave wider outers,
Galois branches, factor sufficiency, original lattice/prescribed shells, complete
multiplicities and weights, uniform actual transfer, the signed every-height
inequality and exact growing-height RH implication open. No history sign,
operator order, parenthesis, original cutoff or height is discarded by this
scoped classification.
