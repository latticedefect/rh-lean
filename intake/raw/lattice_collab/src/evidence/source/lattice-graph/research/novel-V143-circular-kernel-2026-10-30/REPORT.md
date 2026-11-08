# V143 — complete generic circular multiplier law

Release status and evidence: [validation](VALIDATION.json) and
[independent review](review/REVIEW.md). The claims below apply to the frozen
reviewed sources; discovery certificates are separate external evidence.

For every real balanced outer b=(s,u,0,0,t,w,0,0), with s≠0 and t≠0,
and an arbitrary eight-coordinate multiplier a, define the literal operator

    T(b,a)v = −fieldMul a (outer b v) / normSq(b),
    outer b v = b ⋆ (h ⋆ (octConj(b) ⋆ v)).

The weighted scalar-adjoint condition holds **if and only if**
a=circle(a0,a4). Adding the full field-unit equation is equivalent to

    a=(x,0,0,0,y,0,0,0),    x²+y²=1.

This fills the arbitrary-multiplier necessity missing from the already proved
V135/V136 constructed circular family. It includes u=0 or w=0, zero x or y,
and every sign. A characteristic-zero field version makes U=u²+w²≠0 explicit;
for the intended real/rational generic data, balance supplies it. The Lean
proof checks all 64 weighted-adjoint entries of the actual multiplication table,
then eliminates the six forbidden coordinates with polynomial identities.
Selected examples or sampled ranks do not prove this result. All compatible
operators are skew-adjoint: the apparent scalar freedom vanishes.

## Literal signs and complete represented pairs

V134's normalizedOuter convention is positive. Therefore

    T(b,circle(x,y)) = normalizedOuter(b,−x,−y).

For every actual admissible generic multiplier, every nonzero real input i
and arbitrary output j, representation in the original order

    star(j,star(i,v)) / normSq(i) = T(b,a)v    for every v

is equivalent to the existence of l,k∈ℝ with

    i = V135.inFactor(s,u,t,w,−a0,−a4,l,k),
    j = V135.outFactor(s,u,t,w,−a0,−a4,l,k).

Both signed labels and the ordered pair remain indexed. Both physical norms
are equal. This uses V135's complete full-four-coordinate plane; it does not
reinterpret that earlier theorem as restricted to w=0.

For the full original quaternion octB/12 lattice outer presentation
s,t,A,B∈ℤ, u=A/2,w=B−A/2, and rational circle coordinates a0=P/D,a4=Q/D,
D≠0, the two factors are simultaneously in the original lattice exactly on
V136's square mesh

    l=(D/G)m, k=(D/G)n, m,n∈ℤ,
    G=returnContent(s,t,A,B,−P,−Q,D).

Balance and s,t≠0 imply G≠0; it is not an extra assumption. The actual field
unit implies P²+Q²=D². The input physical norm, and hence the output norm, is

    (s²+t²)(D/G)²(m²+n²).

Half-integral u,w and original parity constraints are retained. This arithmetic
endpoint packages original-lattice outers. Arbitrary rational outers outside
that lattice, a reduced primitive norm form, and a new attained-minimum theorem
are not asserted here.

## Reversible circular Galois transport

Let τ_H be the existing actual (+,−,+) field sign action and put
Rb=(−t,u,0,0,s,w,0,0). The literal branch with τ_H and no field conjugation obeys

    T_tau(b,a) = T(Rb,−h·a),
    T(b,a) = T_tau((t,u,0,0,−s,w,0,0),h·a).

The product h·a is field multiplication. The unreduced identity retains the
imbalance Δ=s²+t²−2(u²+w²):

    τ_H(outer b v) − Δ h·(v+h⋆v) = −h·(outer Rb v).

The whole eight-coordinate field-unit product is preserved by −h·a. The
previously proved outer rotation preserves physical norm and original outer
lattice membership. Every represented ordered pair remains literally identical,
so the pair's lattice coefficients, signs, norms and operation order are
unchanged. Any supplied attained minimum transports unchanged. This transport
is valid on the balanced boundaries too, although the new completeness and
mesh endpoints are generic. The τ_H generic full-unit kernel is also exactly
the unit circle, by this reversible transport.

## Evidence and remaining scope

Mathematical sources: CircularKernel, CircularTransport, CircularReturn.
The frozen author build, complete module-based public/private/generated axiom
inventory, and fresh nonauthor review are required for promotion. The exact
external discovery replay is separately recorded; no statistics are used as
proof. Prior validated releases and branch/ remain immutable.

The next bounded task is the enlarged identity kernels at s=0 or t=0, reusing
the universal constraints rather than rebuilding the matrix argument. Complete
boundary field units and real represented planes need separate proofs. Full
profile-preserver converse, complete original-weight coverage, uniform height
transfer, independent signed one-height control and the exact RH implication
remain open. The established actual-height and sign/ascent suppliers persist.
