# Next bounded target: actual profile equality to the signed quadratic laws

Only start after V148 passes its complete release review. Recover canonical
state and restore one nonauthor coordinator. Do not repeat admission, interior
factorization, boundary factorization or symbolic discovery already preserved.

V148 constructs factors **after** a multiplier is admitted. The missing
coverage bridge runs the other way: an arbitrary rational operator preserving
the whole field-norm profile must enter the multiplier classification. Before
new lattice meshes, formalize the concrete signed-quadratic criterion that
supports this bridge. It is a recovered paper argument, not a new discovery.

For every rational linear q-isometry T of the original eight PB coordinates,
with its real extension T_R, prove that

    fieldNormPoly(T_R y) = fieldNormPoly(y) for every real y

is equivalent to the existence of two signs epsilon,delta in {+1,-1} such that,
for every y, the original quadratic forms satisfy

    cm2(T_R y) = epsilon * cm2(y),
    cm3(T_R y) = delta * cm3(y),
    cm6(T_R y) = epsilon * delta * cm6(y).

Retain the actual physical q, all coordinates and linked third sign. Equality
of sampled values or a finite coefficient scan is not the universal proof.
State rationality and invertibility/isometry hypotheses explicitly. A theorem
assuming the desired matching of factors does not discharge the criterion.

Read only the relevant existing suppliers first:
- V114 `collisions/COLLISIONS.md` sections 1–2: factor rigidity and rational
  descent, currently paper scope.
- V132 `CRITERION_SCOPE.md`: extension to the actual composed rational maps.
- V115 `ClockAlgebra.lean` `fieldNormPoly_factorization`: the concrete four
  embedding-modulus factors are already Lean proved.
- V133 `discovery/DISCOVERY.md` section 1: the literal collision convention and
  remaining semilinear passage T=M_a tau, with a*fieldConj(a)=1.

Inspect local Lean suppliers for multivariate factor uniqueness, rank-two
quadratic irreducibility and rational radical independence; use standard proof
infrastructure to formalize this project's argument. Save one bounded packet
with the exact first missing statement. No literature survey or fresh shell
scan. If the existing paper step needs an additional hypothesis, record the
correction before using it. Independent frozen review is required.

After the criterion, the semilinear field-unit classification and specialization
to T=(L_j L_i/n) A_b remain distinct steps. Full arbitrary-outer coverage,
original-lattice/prescribed-shell intersections, source multiplicities and
original weighted normalization are separate. The signed every-height bound,
uniform actual H-G transfer and exact growing-height implication to RH remain
three open obligations. This document starts no unattended successor.
