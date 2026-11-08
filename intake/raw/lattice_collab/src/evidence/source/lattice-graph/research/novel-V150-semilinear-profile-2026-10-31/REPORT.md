# V150 — field-unit × Galois representation

For every rational 8×8 matrix M preserving the actual physical normSq on
all rational vectors, if its real coefficient extension T preserves the
entire fieldNormPoly on all real vectors, there are one rational multiplier
a and three fixed Boolean labels e,d,k such that, for every real vector y,

    T(y) = fieldMul(castQ a, V146.galoisMap(e,d,k,y)),
    fieldMul(a, fieldConj(a)) = ![1,0,0,0,0,0,0,0].

The endpoint is `DesertOctavian.V150.rational_matrix_profile_representation`
in [SemilinearProfile.lean](formalization/SemilinearProfile.lean). It assumes
neither a representation nor an abstract identification with a number field.
The multiplier is extracted from T at the actual multiplicative identity.
The imaginary-block label k is independent of the linked cm6 label e*d.

V149 supplies exact modulus matching. [PlaneOrientation](formalization/PlaneOrientation.lean)
proves that one fixed rotation or reflection acts at the matched place.
[FieldEmbedding](formalization/FieldEmbedding.lean) proves the actual field
product/conjugation evaluation rules and rational PB injectivity using V149's
radical independence. [FieldGalois](formalization/FieldGalois.lean) identifies
the actual Galois action and its continuous real extension. Rational
injectivity recovers the complete eight-coordinate equation and full field
unit; density extends the resulting map equality to every real input.
One embedding is not asserted to be injective on real eight-space.

The result is universal algebra, with no statistics or finite sampling as
proof. Source-matched author build and exhaustive declaration/axiom evidence
are in [AUTHOR_VALIDATION.json](formalization/AUTHOR_VALIDATION.json).
Completion requires independent semantics, fresh build and object comparisons in
[the review](review/REVIEW.md); the preserved release gate is
`python3 verify.py --check-only`.

The theorem addresses semilinear representation at the stated symmetry scope. Actual
collision specialization, coverage of arbitrary outer components,
original-lattice/prescribed-shell intersections, source multiplicities and
original arithmetic weights remain separate. Uniform transfer, the signed
one-height bound and the exact growing-height implication to RH remain open.
See [the next target](NEXT_TARGET.md) and the [minimal dependency map](../rh-coordination/RH_PROOF_MAP.md).
