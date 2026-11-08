# V167: the actual incidence differential has kernel dimension at most four

Build and independent release status are recorded in VALIDATION.json and
review/REVIEW.md. The intended objects remain V164 PairR and branchEnvelope:
the original eight input and eight output coordinates, with all eight labels.

For each fixed outer b and label tau, define F=tau composed with A_b inverse
and the existing K=V160.admissionSubmodule F. A fixed finite-dimensional linear
projection R has kernel exactly K. It is chosen from K before any pair p.
Let a=V164.forcedMultiplier b (u,v), B(a)x=fieldMul a(Fx), and

    H(a,u)x = B(a)(star (octConj u) x) - star (B(a)(octConj u)) x.

The finite residual C:PairR -> R^82 contains

    (R a, normSq a - 1, normSq u - 1,
     v - B(a)(octConj u), (H(a,u)(coordinateBasis r))_(r:Fin8)).

For every nonzero outer, every exact branch point has C(p)=0. The branch retains its full
field-unit, unit-pair, basis-operator and all-real profile equations. The zero
set of C may be larger; no equality with the exact branch is asserted.

The exact strict derivative is proved for every b,F,R,p, with no branch or
regularity premise. For h=(xi,eta), put c=A_b(coordinateBasis 0) and

    alpha = star eta (star u c) + star v (star xi c).

Then

    DC(p)h = (R alpha, 2< a,alpha >, 2< u,xi >,
              eta - B(alpha)(octConj u) - B(a)(octConj xi),
              (H(alpha,u)e_r + H(a,xi)e_r)_r).

The brackets are the actual physical weighted inner product. Continuous
bilinear maps are constructed from the actual star/field products; strict
chain and product rules prove this formula. It is not merely a formal variation.

At every branch point of every nonzero nonpreserving real outer and every label,

    finrank_R ker(DC(p)) <= 4,
    12 <= finrank_R range(DC(p)).

To prove the bound, alpha maps the kernel into K intersect a-perp. V166 gives
finrank(K)<=4 and the branch gives a in K with normSq(a)=1, so this image has
dimension at most three. In its zero fiber, all eight H columns imply the full
homogeneous factorization equation. V133 and the exact V164 strict Gram law
force xi into span{conj(v),u}. Orthogonality to unit u then gives

    xi = r * (conj(v) - <u,conj(v)> u),
    eta = B(a)(conj(xi)).

Thus that fiber has dimension at most one, including a zero generator. Rank-
nullity gives four; the original pair space has dimension sixteen, giving
twelve independent linearized constraints. Every generic algebraic hypothesis
is explicitly discharged on the actual derivative kernel.

No sampled ranks, full-support coordinate assumptions or regular-stratum
restriction occurs. All zero-coordinate strata and empty branches remain.
No claim is made that the exact branch itself is a manifold. Original-axis
selection, local inverse-function injectivity, compact finite projection cover
and its dilation stability remain separate tasks. Integer counts, any needed
shell lower bound, signed residual control and all three RH duties remain open.
The actual-height connection, V159 baseline/residual and V164 raw dilation are
preserved. See NEXT_TARGET.md.
