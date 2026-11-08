# V206 all-positive CM fibers

Status: exact external certificate and paper argument, 2026-11-01. No Lean
candidate, proof promotion, or independent mathematical review is claimed.
The bounded test succeeds. The four planes themselves are known from V113/V114.

For arbitrary real vectors x,y with a=q(x)>0 and b=q(y)>0, the following are
equivalent:

1. For every real input v and each f in {cm2,cm3,cm6},
   a f(y⋆v)=b f(x⋆v), with the literal ClockAlgebra.star product.
2. Either y=c x for some nonzero real c, or x and y both lie in the same plane
   W among {(0,7),(1,5),(2,4),(3,6)}.

In the proportional case c²=b/a. For rational coordinate vectors the scalar
c is rational, by taking any nonzero coordinate of x. No rationality of a
square-root normalization, field automorphism, or relative map is used.

## Exact source-derived coefficient mechanism

The script parses star, normSq and all three CM forms directly from
formal/modern/ClockAlgebra.lean. Its source SHA256 is
02dbcd9f1c9ff4afbbb14641e4d1f99d3d3b08c6c8ea3fe8ccb8cd7574baa63e.
The script and certificate record their own hashes. It reuses the monomial and
polarized-entry conventions of V205/quadratic_support.py without importing that
script or using any computed result as a premise.

Write d=(1,2,3,6,1,2,3,6) and m(x)=(x_i x_j) for i≤j. Define

    E_f(x;i,j) = (f(x⋆(e_i+e_j))-f(x⋆e_i)-f(x⋆e_j))/2.

This also gives the matrix diagonal when i=j; no off-diagonal coefficient
factor is suppressed. Let Bm(x) consist of q(x), followed by the 108 E entries
for the three CM forms. Let Tm(x) consist of the 24 x_i x_j whose coordinates
are in different W planes, followed by

    g0(x)=x0²+6x7²,       g1(x)=2x1²+2x5²,
    g2(x)=3x2²+x4²,       g3(x)=6x3²+3x6².

The certificate gives explicit rational matrices C and R in sparse form and
checks C B=T and R T=B exactly. Here B has shape109×36 and T has rank28.
Thus rank(B)=28. No floating point rank threshold, experiment over input
samples, or numerical square root occurs.

The eight kernel basis directions are, for each W pair(i,j), the coordinate
monomial direction e_(i,j) and the diagonal direction
d_j e_(i,i)-d_i e_(j,j). The script checks B K=0 and rank(K)=8. Rank-nullity
then proves this is the full kernel. The sparse certificate contains every
recovery identity, every reverse identity, and every kernel vector.

For a compact example, put A=E_cm2(x;0,1), B'=E_cm3(x;0,2),
C'=E_cm6(x;0,3). Then

    g0=(q+A+B'+C')/4,  g1=(q-A-B'+C')/4,
    g2=(q+A-B'-C')/4,  g3=(q-A+B'-C')/4.

One recovered cross product is

    x0 x3=(E_cm2(x;0,2)+E_cm2(x;4,6))/12.

All 24 products, including those needing cm3 entries, are in the JSON.

## Paper proof, including every support degeneracy

Assume(1). Polarization transfers the three equalities to every E entry.
The q row also transfers because a q(y)=b q(x)=ab. Applying C gives

    a y_i y_j=b x_i x_j                 (coordinates in different W planes),
    a g_r(y)=b g_r(x)                   (r=0,1,2,3).                 (*)

All weights in g_r are strictly positive. Therefore g_r(z)=0 if and only if
both coordinates of z in that plane vanish. Since a,b>0, x and y have exactly
the same active planes. There is at least one active plane because q(x)>0.

If precisely one plane is active, both vectors lie in that same plane, as
required. This includes either or both vectors lying on a coordinate axis;
we do not divide by any coordinate in this case.

Otherwise choose two distinct active planes r,s and coordinates i∈r,j∈s
with x_i≠0 and x_j≠0. The cross identity gives a y_i y_j=b x_i x_j≠0,
so y_i,y_j≠0. Put c=y_i/x_i, which is nonzero. Using coordinate i in(*)
shows y_k=(b/(a c))x_k for every coordinate k outside plane r. In particular,
this holds throughout plane s. Since g_s(x)>0, its block identity gives

    a (b/(a c))²=b, hence a c²=b.

Here all divisions and cancellations are justified by a,b,c,g_s(x)≠0.
Consequently b/(a c)=c, so y_k=c x_k outside r. Finally use coordinate j
(now y_j=c x_j with c x_j≠0) in the cross identities to obtain the same
formula for both coordinates in r. Thus y=c x. The argument covers two,
three, or four active planes and arbitrary zero coordinates inside them.

Conversely, y=c x implies b=c²a and all three equalities by bilinearity of
star and homogeneity of the CM forms. If x,y lie in the same W plane, every
cross-plane product is zero and the only possibly nonzero block norm is q.
Therefore a Tm(y)=b Tm(x), and multiplying by R gives a Bm(y)=b Bm(x).
Equality of all polarized entries is equality of each quadratic form, giving
(1) for every real v. This proves both directions without an unproved
generic-support assumption. The zero vector is excluded explicitly by the
positive norm premises; no statement is asserted for a=0 or b=0.

For rational x,y in the proportional branch, choose any i with x_i≠0.
Then c=y_i/x_i lies in Q, and b/a=c² is a rational square. Thus two positive
rational norms with nonsquare ratio force the same-plane branch, if their
CM collision is all-positive. This is not a statement about the other three
linked sign patterns or about simultaneous original-shell membership.

## Same-plane check and scope

The certificate also checks directly that the normalized CM tuple on each
plane is its fixed signed copy of the tuple at identity:

| Plane | cm2 | cm3 | cm6 |
|---|---:|---:|---:|
| (0,7) | +1 | +1 | +1 |
| (1,5) | −1 | −1 | +1 |
| (2,4) | +1 | −1 | −1 |
| (3,6) | −1 | +1 | −1 |

These four planes preserve the full field-norm profile, but distinct planes
do not share one all-positive CM tuple. In particular this argument never
identifies an all-positive place label with a full Galois identity: the
conjugation parameter retained by V150 is immaterial to this coefficient
proof.

V114 COLLISIONS.md §2 supplies the known rational same-Galois-label line
argument and exact W-plane kernels, and V113 supplies the planes. The new
bounded output here is explicit q+CM recovery and the all-real coefficient
fiber argument. The dedicated coordinator's targeted inspection found no
existing Lean theorem at this two-lift all-positive scope. It is not a claim
of novelty beyond the inspected repository. V205's nontrivial linked-sign
support results and rational full-profile criterion remain separate inputs.

The first useful Lean supplier would be the 28 coefficient-recovery
identities on the actual star and CM forms, followed by the elementary
rank-one fiber argument above. Matrix rank or Python output must not be a
premise. Root has selected no Lean unit. A future endpoint could state the
two-way all-positive criterion over arbitrary real lifts, then derive the
rational scalar corollary. An actual ShellIndex corollary must explicitly
retain physical k/12 and the norm parameters; none is supplied here.

This gives no independent signed mixedGate estimate, weighted shell law,
distinct-prime full-sign classification, or RH implication. It changes none
of the proved actual-height, uniform-transfer or phase-lock results.

## Reproduction and handoff

From the repository worktree root, run:

    python3 research/candidates/v206-profile-realization/positive/coefficient_fibers.py

The script writes JSON to stdout only. A fresh repeat was byte-identical to
.build/v206-positive/coefficient_fibers.initial.json; the retained artifact is
coefficient_fibers.json. SymPy1.14.0 was used. All exact assertions passed.
No Lean build or shell enumeration was run; all jobs are complete. The next
action is root/coordinator inspection and possible independent review or
selection of a concrete Lean supplier, without automatically starting one.
