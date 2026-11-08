# Exact profile criterion: scope review

Root paper review, 2026-10-30. This is not a Lean proof.

V114 collisions/COLLISIONS.md section1 proves a full quadratic-form criterion
for normalized rational left maps. Its argument also applies to the composed
maps used here: an invertible rational q-similitude normalized by its positive
square root. The conjugate A_b is rational and q-orthogonal. Composing with
R_bar(i) retains rational coefficients for its normalized quadratic forms.

Each normalized field-norm profile factors over the reals into four distinct
positive semidefinite rank-two quadratic forms. Their common maximum on the
q-unit sphere is4. Equality of products matches irreducible factors, and the
common maximum removes proportionality. Matching the (++ ) factor and comparing
coefficients in the rationally independent basis 1,sqrt2,sqrt3,sqrt6 forces
exactly (b,c,d) -> (epsilon*b,delta*c,epsilon*delta*d). Conversely these four
sign triples permute the factors. Thus retaining all108 upper-triangular
coefficients and a reduced common denominator determines whole-profile equality,
not sampled equality. Canonicalization by the first nonzero b and c entries
is legitimate because the invertible congruence preserves nonzero forms.

Grouping outer profiles by this exact key preserves multiplicities. Pullback
by a subsequent fixed linear map preserves their equality. The return lookup
must keep the literal order:
Q o R_j R_i A_b = Q iff Q o R_j = Q o A_b^-1 R_bar(i).
Because A_b^2=-I and Q is even, the latter can use Q o A_b instead of Q o A_b^-1.
No octavian reassociation is used: these are compositions of linear operators.

The V114 factor/irreducibility argument and complete-shell cache coverage are
paper/external dependencies. A successful integer scan does not make them Lean
theorems. Full intended-object formalization and independent review are needed
before promoting a coefficient or a universal calibration rejection to Lean.
