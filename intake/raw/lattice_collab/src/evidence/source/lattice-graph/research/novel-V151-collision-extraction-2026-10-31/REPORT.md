# V151 — actual collision extraction

For every rational outer b≠0 and ordered rational i,j with
n=normSq(i)=normSq(j)>0, use the literal original-table operator

    A_b(y)=normSq(b)⁻¹ · outer(b,y),
    T(y)=n⁻¹ · star(j,star(i,A_b(y))).

If fieldNormPoly(Ty)=fieldNormPoly(y) for every real y, there are one rational
full FieldUnit a and three fixed Boolean labels e,d,k with
T(y)=fieldMul(castQ a,galoisMap(e,d,k,y)) for every real y. Physical isometry
and rationality of T are derived from the original octavian table laws;
neither they nor a semilinear representation are premises. No balanced or
four-coordinate restriction is imposed on b. The profile equality is the
explicit collision condition; it is not asserted for arbitrary equal-norm pairs.

The same witnesses supply the inverse-outer admission operator

    B(y)=−normSq(b)⁻¹ · fieldMul(a,galoisMap(e,d,k,outer(b,y)))
        =n⁻¹ · star(j,star(i,y)).

This identity holds over the rational coordinates and after extension on all
real inputs. Its weighted symmetric part is exactly

    <Bv,z> + <v,Bz> = [2<j,octConj(i)>/n] · <v,z>.

Thus B satisfies the existing ScalarSymmetric predicate. The e=false branch
is identified with V146.negativeOperator, retaining all unit coordinates,
labels, factor order, parentheses, and the positive common norm.
The central endpoint is
`DesertOctavian.V151.actual_collision_rational_admission` in
[CollisionExtraction.lean](formalization/CollisionExtraction.lean).

[CollisionCore](formalization/CollisionCore.lean) derives actual linearity,
physical isometry, rational casts and A_b²=−I from V133/V134 suppliers.
[ScaledAdjoint](formalization/ScaledAdjoint.lean) retains the exact scalar under
scaling. The extraction then applies V150 and removes A_b using its proved
inverse −A_b. Rational admission uses the same witnesses as the all-real map.

Source-matched author build and exhaustive axiom evidence are recorded in
[AUTHOR_VALIDATION.json](formalization/AUTHOR_VALIDATION.json). Completion
requires the independent semantic review, fresh build and matching objects in
[review/REVIEW.md](review/REVIEW.md), with preserved release checked by
`python3 verify.py --check-only`. No statistics or finite samples are proof.

This is a universal necessary admission law for actual full-profile collisions.
It does not prove that every scalar-adjoint full-unit candidate has octavian
factors. Classification and factor sufficiency for arbitrary outer components,
original-lattice/prescribed-shell intersections, complete multiplicities and
original weights remain separate. Uniform transfer, independent signed control
and the exact growing-height implication to RH remain open.
See [NEXT_TARGET](NEXT_TARGET.md) and the [dependency map](../rh-coordination/RH_PROOF_MAP.md).
