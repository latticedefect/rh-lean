# V134 — balanced exceptional factors

**Status: proved in Lean, independently reviewed and source-matched.**
No RH obligation is closed. The new result treats the project’s actual product,
field product and weighted norm, with every factor order explicit.

Write h=e4, L_b(v)=b star v, M_a(v)=fieldMul a v, and
A_b=L_b L_h L_bar(b)/q(b). A field-circle multiplier is a=x+yh with x²+y²=1.

## Exact exceptional component

For every nonzero real b, M_h O_b+O_b M_h is scalar, where O_b=q(b)A_b,
if and only if

    b2=b3=b6=b7=0,
    b0²+b4²=2(b1²+b5²).

On this component the anticommutator is zero. This precisely detects one extra
multiplier branch of V133's exceptional locus; it does not classify every
exceptional branch or all profile collisions.

Put b=(s,u,0,0,t,w,0,0), alpha=s²+t²−2u²−2w²,

    r=2t·1−2s·h,
    z=(ux−wy)e1+(uy+wx)e5.

The universal polynomial identity, before imposing balance, is

    M_a O_b = L_r L_z + alpha M_a L_h.

It holds over every commutative ring. Thus the real balanced component
alpha=0 has an explicit representation for every point of the field circle.
There is no generic-rank inference or sampled parameter premise.

## Complete represented plane and direct full-profile equality

Let b be nonzero and balanced, a be on the field circle, B=M_a A_b,
and let the input factor i be nonzero. The identity

    L_j L_i/q(i) = B

holds exactly when

    i belongs to span_R{bar(r),z},  and  j=B(bar(i)).

The output is forced and q(j)=q(i). This includes circle endpoints and real
parameter degeneracies allowed by the explicit hypotheses. The Gram law from
V133 proves exhaustiveness of this plane; the direct product identity proves
representability. Neither is inferred from a matrix rank alone.

Furthermore B A_b=−M_a and the field circle preserves fieldNormPoly. Therefore
these represented pairs give, for every real input v,

    fieldNormPoly((j star (i star (A_b v)))/q(i))=fieldNormPoly(v).

This forward full-profile construction needs no general profile-to-semilinear
classification premise. The converse classification remains open in Lean.

## Boundary and evidence

The full real algebraic family is not a proof that the forced j belongs to
the original octavian lattice whenever i does. Rational/actual-lattice return,
complete shell coverage and original arithmetic-weight control are separate.
Both signs, factor order, norms, multiplicities and prime powers stay retained.

[Discovery](discovery/DISCOVERY.md) separately classifies eight multiplier
kernels and four represented conics on a rational three-coordinate slice.
Its rational exclusions and real-axis exceptions retain paper/external scope.
The root symbolic residual-energy observation is also external, not a Lean
premise or a claimed bound for the signed reader.

Proof modules are [Shared](formalization/Shared.lean),
[Detection](formalization/Detection.lean), [BalancedPlane](formalization/BalancedPlane.lean)
and [Collision](formalization/Collision.lean). Both fresh pinned Lean 4.28
builds passed at default limits; all six compiled objects match. Exact module
enumeration and named transitive audits cover 47 public, 27 private,
26 generated and 36 upstream declarations: 136 distinct names, using only
`propext`, `Classical.choice`, `Quot.sound`.

See the [independent review](review/REVIEW.md), [frozen validation](VALIDATION.json)
and [next target](NEXT_TARGET.md). All 7,250 prior research Lean sources and
53 separately tracked Prime paths remain unchanged. The independent paper
review also passes the rational-slice certificates without promoting them
to Lean or importing them as proof premises.
