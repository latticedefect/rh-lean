# V157 rational factors on the remaining slice

The formalized scope is below. Completion is determined by the frozen
[release validation](VALIDATION.json) and [independent review](review/REVIEW.md),
with source hashes, default-limit builds and transitive axiom evidence.

For arbitrary rational full8 vectors b,a, assume b has support{0,2,4}, b4≠0,
a is a full field unit, and the actual identity inverse-outer operator B is
ScalarSymmetric. V156 supplies the full multiplier kernel; no multiplier
support, generic nonzero-coordinate or positive-Gram assumption is added to
the endpoints.

The explicit polynomial construction gives F,P and N>0, with Q=q(b)>0:

    B=(Q*N)⁻¹ L_P L_F,    q(F)=N,    q(P)=Q²*N.

Thus i=F and j=P/Q are rational factors with the same positive physical norm.
For every rational i≠0,j, equality L_j L_i/q(i)=B on every real input holds iff

    j=B(bar(i)),    i∈span_Q(bar(P),F).

Every represented pair has equal positive norms. All coordinate-zero
intersections remain included. Every real scalar operator, including ±I, is
excluded on this rational identity slice by a proved nonzero coordinate.
The actual PB products, conjugations, inverse-outer normalization and literal
order are retained throughout.

[FactorAdmission.lean](formalization/FactorAdmission.lean) contains the actual
endpoints; [SliceFactors.lean](formalization/SliceFactors.lean) proves the
polynomial identities and positive Gram determinant. The former reuses V144’s
complete factor-plane theorem instead of deriving it again. The conic
exclusions in [RationalConic.lean](formalization/RationalConic.lean) formalize
V134’s earlier paper argument. The bounded [historical audit](analysis/history/REPORT.md)
found no complete matching connection in its inspected statements; this is
not a corpus-wide novelty claim.

Exact external discovery supplies sixteen checks covering 282 polynomial
entries, including all 64 ordered-product entries and explicit ideal
certificates. It guided the construction; it is not a Lean premise or a
statistical proof. Verification records distinguish author replay from the
independent review replay. All 56 imported source/object pairs retain their
preserved V156/V144 release provenance. The earlier arithmetic wrapper is
preserved in analysis/root/arithmetic-wrapper.sh; the integration wrapper adds
only the read-only mounts required to reuse V144.

No original lattice membership, prescribed shell, primitive count, source
multiplicity, original-weight cancellation or height estimate is asserted.
Other outer/Galois coverage, uniform actual H−G transfer, the signed
every-height bound and the exact growing-height implication to RH remain
separate obligations.

**Mandatory next:** perform the [dependency-map and historical-work
reconciliation](NEXT_TARGET.md). Identify exact remaining statements and
connections enabled by newer proofs before selecting another derivation.
