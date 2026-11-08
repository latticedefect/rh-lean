# V166: universal actual admission rank

This bundle formalizes the universal rank bound below. Build and independent
release status are recorded separately in VALIDATION.json and review/REVIEW.md.

The theorem states that for every nonzero real outer b whose actual normalized
outer A_b does not preserve fieldNormPoly Q, and every Galois label triple,

    finrank_R (V160.admissionSubmodule (V160.inverseOuterGalois b e d k)) <= 4.

The submodule contains every admitted real multiplier. No full-unit,
represented-pair, generic-coordinate, sampled-rank or nonzero individual
coordinate premise is used. The full scalar-adjoint admission predicate, physical weighted form
and literal Galois-after-inverse-outer order are retained.

The proof uses V165's energy law and the actual four complex places. It
constructs a real linear injection of the admission space into four real
coordinates. If transport mixes two distinct places, their energies agree for
every admitted multiplier. Additional energy equalities let two place values
determine the multiplier. Otherwise the remaining two places are isolated.
For a multiplier vanishing at the mixed place, admission forces its scalar to
zero. At each isolated place an isometric column gives a nonzero linear equation;
one complementary real coordinate determines the remaining place value. This
handles the two-plus-one-plus-one case without any generic rank assumption.

Nonpreservation supplies an off-diagonal mixed block: a completely block-diagonal
physical isometry preserves each place energy and therefore their product Q.
The exact Galois and inverse identities transfer that implication to A_b.
Actual place reconstruction connects this four-place linear argument to the
original eight-coordinate admission submodule.

The equivalent corollary proves that more than four independent admitted
directions force Q(A_b x)=Q(x) for every real input x. No sharpness of the bound
is asserted.

This rank statement is a necessary next input to the original-coordinate
projection problem. It does not prove a differential-kernel estimate, finite
projection cover, integer count, shell lower bound, residual estimate, baseline
value or any RH obligation. Those remain separate; see NEXT_TARGET.md. Numerical
or statistical calculations are not proof premises.
