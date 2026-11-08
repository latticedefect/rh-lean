# V147 negative-epsilon interior factorization

Proof scope: universal interior ordered-factor construction and complete real
factor planes over the original octavian multiplication table.

[Lean sources](formalization/NegativeFactors.lean),
[pair classification](formalization/NegativePairs.lean),
[author build and axiom audit](formalization/AUTHOR_VALIDATION.json),
[independent review](review/REVIEW.md), [release validation](VALIDATION.json).

## Universal law

Use the actual radical-coordinate octavian product `star`, separate field
product and physical norm with weights `(1,2,3,6,1,2,3,6)`.
Let `b=(s,u,0,0,t,w,0,0)` be balanced, and set
`Q=s²+t²=2(u²+w²)>0`, so `normSq(b)=2Q`.
For epsilon=-1, kappa=-1 put `alpha=a·tau(u e1+w e5)`.
V146 supplies every admitted interior multiplier through one of these conics.

| delta | alpha | right factor i0 | left factor j0 | unit equation |
|---|---|---|---|---|
| + | x e2+z e4 | t e0+s e4 | -x e2-z e4 | z²+3x²=Q |
| + | y e3+z e4 | -s e0+t e4 | -z e0+y e7 | z²+6y²=Q |
| - | z e0+x e6 | -s e0+t e4 | -x e2+z e4 | z²+3x²=Q |
| - | z e0+y e7 | t e0+s e4 | -z e0-y e7 | z²+6y²=Q |

The exact normalized operator is

    B(v)=negativeOperator(delta,-,b,a,v)=Q⁻¹ · j0 star (i0 star v),
    normSq(i0)=normSq(j0)=Q.

All four product identities are polynomial identities before normalization,
valid over commutative rings. The construction after normalization stays in
the original characteristic-zero coefficient field. In particular, rational
inputs give rational factors without adjoining a square root. Every signed
conic label, zero endpoint and overlap remains included.

For real interior parameters `s≠0` and `t≠0`, the pair Gram determinant is

    D=Q·d·c² + z²·(t² if delta=+ else s²)>0,

where `(d,c)=(3,x)` or `(6,y)`. Applying the already verified V133/V144 law
to the exact operator gives the exhaustive classification, for every
nonzero input factor i:

    Q_i⁻¹ · j star (i star v)=B(v) for all v
      iff i=l·conj(j0)+k·i0 and j=B(conj(i)) for some real l,k,

where `Q_i=normSq(i)`. The matching output has the same positive physical norm.
The complete V146 label theorem is needed to cover every admitted actual
interior multiplier, not only a chosen subfamily of labels.

## Scope and outstanding work

The Lean endpoint supplies the interior admission-to-rational-factor passage.
The exact source/operator order and symmetric scalar are retained. Equal physical norms do not establish
membership in the original octavian lattice or a prescribed prime-power shell.

The discovery directory also records boundary candidate laws at paper/external
scope. Their complete rational classification is not part of the selected Lean
endpoint; B5 one-axis reduction is rational-only. The conic formulas themselves
remain valid on boundaries, but positive Gram and exhaustive two-plane conclusions
require their stated hypotheses. Scalar exceptions must not be discarded.

Full-profile converse, complete original-weight coefficient coverage, independent
signed every-height bound, uniform actual transfer and exact RH implication
remain open. Statistics or numerical samples supply no proof assumptions.

The build audits 23 public, 32 private and six generated declarations, plus
16 named suppliers; only `Classical.choice`, `Quot.sound` and `propext` are
permitted. Four fresh modules include the two mathematical modules and the
inventory/audit instrumentation. Prior mathematical sources are preserved.
