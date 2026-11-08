# V148: complete rational negative-epsilon factor existence

V148 completes the boundary laws and combines them with V147's interior proof.
The scope is the actual balanced full4 family, with original multiplication,
physical norm and signed multiplier retained. Independent release evidence is
recorded in `review/REVIEW.md`, `formalization/AUTHOR_VALIDATION.json` and
`VALIDATION.json`; canonical promotion waits for all release gates.

For every rational nonzero

    b=(s,u,0,0,t,w,0,0),  s²+t²=2(u²+w²),

and every delta,kappa, let a satisfy the full field-unit equation and let the
literal negative-epsilon normalized operator B have scalar symmetric part.
Then there are rational nonzero I,J such that

    normSq(J)=normSq(I)>0,
    B(v)=normSq(I)⁻¹ · J⋆(I⋆v)   for every v.

This is `negative_balanced_rational_factors_nonzero` in
[NegativeComplete.lean](formalization/NegativeComplete.lean). It includes all
interior and boundary cases; no rational field extension is used. The original
outer norm remains N=2Q, Q=s²+t². Factor norm need not equal Q on boundaries.
Coordinate t is unrelated to analytic height.

## Boundary laws

[NegativeRankOne](formalization/NegativeRankOne.lean) extracts W/B4 rank-one
labels over the same characteristic-zero field, using the full unit equations
and V139's all-pivot lemma. All zero rows, columns and signed labels are
retained. The product is B=c⁻¹ L_P L_bar(R), with
normSq(P)normSq(R)=c² and weightedInner(P,R)=0.
The four product identities hold over commutative rings.

[NegativeRankPairs](formalization/NegativeRankPairs.lean) proves every real
representing input and its unique output are

    i=l·bar(P)+m·bar(R),
    j=c⁻¹(-l·normSq(P)·R+m·normSq(R)·P).

Both physical norms equal l²normSq(P)+m²normSq(R), positive for nonzero (l,m).
Positive Gram excludes scalar degeneration on W/B4. The actual-unit endpoint
extracts all labels before applying this exhaustive pair law.

[NegativeAxis](formalization/NegativeAxis.lean) proves the rational B5 cross
relations force at most one of p,r,x,y to be nonzero. Nonsquareness of 2 over
Q is an explicit proved ingredient. The four retained conics have weights
1,2,3,6. Axis product identities are formalized over characteristic-zero fields.
They give actual rational factors for every admitted rational B5 multiplier.

[NegativeAxisPairs](formalization/NegativeAxisPairs.lean) proves complete real
pair laws under explicit one-axis hypotheses. A nonzero axis has input plane
(1,5), (3,6), (2,4) or (0,7), respectively, and forced output B(bar(i)).
The unit conic supplies equal physical norms. When the axis is zero, B=±I:
every nonzero eight-coordinate input has exactly one matching output of the
same norm. Scalar endpoints and conic overlap remain labelled.

Rational B5 exhaustion is not asserted over arbitrary real B5 inputs. The real
plane laws and rational arithmetic exhaustion are separately scoped theorems.
Octavian and field multiplication, and their norms, remain distinct throughout.

## Evidence and remaining obligations

The pinned offline build uses Lean 4.28.0, mathlib
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`, and default proof limits. The audit
enumerates all constants introduced by the five mathematical modules, including
private and generated helpers, as well as named original-object suppliers.
Only the standard axioms are allowed. An independent fresh build and semantic
review are required before the release is recorded. The source/object supplier
manifest preserves 62 previous pairs; no old mathematics is rebuilt or edited.
Statistics and unchanged external symbolic certificates are not Lean premises.

The [next target](NEXT_TARGET.md) is the recovered paper bridge from actual
full-profile equality to the linked quadratic sign laws, followed by rational
semilinear descent. This addresses coverage before new lattice bookkeeping.
Original-lattice/prescribed-shell return, arbitrary-outer coverage, source
multiplicities and original-weight normalization remain separate. The signed
every-height bound, uniform H−G transfer and exact growing-height implication
to RH are still open. This factorization theorem closes none of those three.
