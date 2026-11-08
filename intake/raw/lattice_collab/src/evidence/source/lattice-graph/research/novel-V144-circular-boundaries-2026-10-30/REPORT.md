# V144: complete circular boundary operators and pairs

This release extends V143's generic identity-Galois classification to both
nonzero balanced boundaries. Release status and reproducible evidence are in
[VALIDATION.json](VALIDATION.json) and the independent [review](review/REVIEW.md).
It does not establish a signed arithmetic bound or an RH implication.

Write b=(s,u,0,0,t,w,0,0), U=u²+w², and retain the literal operator
T(b,a)(v)=−a·[b⋆(h⋆(bar(b)⋆v))]/normSq(b). The dot is field multiplication;
the stars and parentheses are octavian multiplication. Physical norm is distinct
from the field-norm readout J. Here t is a coordinate, not analytic height.

## Exact scope

For s=0,t≠0,t²=2U the full scalar-adjoint kernel is
a=x e0+z e3+y e4+k e7. For t=0,s≠0,s²=2U it is
a=x e0+z e2+y e4+k e6. In either case the full eight-coordinate condition
a·fieldConj(a)=1 is equivalent to

    x²+y²+d(z²+k²)=1,    xz+yk=0,

where d=6 on the first boundary and d=3 on the second. The kernel and unit
theorems hold over characteristic-zero fields with U≠0 explicit where needed;
real balance and the nonzero active coordinate supply U≠0. These are universal
identities and equivalences, not estimates from samples.

Every such unit has labels in the same coefficient field:

    (x,y,z,k)=(p0 q0,p0 q1,−p1 q1,p1 q0),
    (p0²+d p1²)(q0²+q1²)=1.

All rank-one pivots, signs and zero labels remain included. No square-root
normalization is used, so rational labels remain rational. Define

    Q=(u q0−w q1)e1+(u q1+w q0)e5.
    s=0: P=p0 e0+p1 e7,       c=−1/t.
    t=0: P=p0 e4−p1 e2,       c=1/s.

The literal operator is exactly T(v)=c P⋆(Q⋆v). The corresponding unreduced
ring identities also retain the imbalance correction −(active²−2U)M_a L_h.
Norm(P)Norm(Q)=active² and P is orthogonal to bar(Q), giving positive Gram.
This both identifies the operator and enables the previously proved universal
defect/Gram theorem to exhaust its represented inputs.

For every real i≠0 and j, the identity

    j⋆(i⋆v)/Norm(i)=T(v)  for every v

holds if and only if there exist real λ,μ with

    i=λ bar(P)+μQ,
    j=c[λ Norm(P)Q+μ Norm(Q)P].

Theorems cover all actual admissible multipliers, not only a selected labelled
family. Every represented pair has equal physical norms. No scalar operator
exception survives: the zeroth coordinate of T(e0) is zero, while T preserves
the physical norm. Neither sign, factor order nor the forced output is discarded.

## Proof and evidence

- [CircularBoundaryKernel.lean](formalization/CircularBoundaryKernel.lean):
  complete boundary kernels, full units, same-field labels, actual real wrappers.
- [CircularBoundaryOperators.lean](formalization/CircularBoundaryOperators.lean):
  unreduced and normalized signed factorization, output identities, norms and Gram.
- [CircularBoundaryPairs.lean](formalization/CircularBoundaryPairs.lean):
  complete represented-pair iff, actual-input coverage, equal norms, scalar exclusion.

The pinned offline Lean4.28 workflow uses default limits, complete public,
private and generated declaration inventories, named transitive axiom audits,
and a fresh independent source-matched build. Prior source/object pairs are
checked against their captured releases. Standard Lean/mathlib infrastructure
formalizes the discovered identities; no custom unproved axiom, admission,
native shortcut or statistics supplies a proof.

[Discovery replay](discovery/replay.py) is a separate exact external polynomial
certificate. Its rational pure-extra exclusion is a paper descent argument,
explicitly not a Lean result here. Same-field labels and real pair completeness
do not require that exclusion. The rational noncircle examples are illustrative,
not a replacement for universal endpoints.

## Remaining boundary

No original octB/12 lattice mesh or attained boundary minimum is claimed here.
V143's exact circular τ_H transport remains available, but no additional
transport endpoint is authored in this release. Other components, full-profile
converse, complete original-weight source coverage and the independent signed
coefficient law remain separate. The existing actual-height connection is
preserved. Uniform H−G transfer, signed one-height control and the exact
moving-height RH implication all remain open.
