# V147: negative admission has actual rational ordered factors

31 October 2026. **Paper argument with exact external symbolic certificates.**
This report is not a Lean promotion. It classifies the admitted rational
operators in V146's domain; the full-profile converse, original-lattice shell
coverage, weighted source law, quantitative estimates and all three RH duties
remain separate. Root has assigned a formalizer the four interior laws below.

## Domain, normalization, and first decisive calculation

Use the actual `starZ` and separate `fieldZ` tables, parsed from
`lean-generations-2026-10-26/Generations/Octavians24.lean`. Write
`D=diag(1,2,3,6,1,2,3,6)`, `q(v)=vᵀDv`, `bar` for octavian
conjugation, `c` for field conjugation, `L_v` for actual left multiplication,
and `M_v` for field multiplication. In particular `M_h` and `H=L_h` differ.

For the nonzero rational balanced outer

    b=s e0+u e1+t e4+w e5,    s²+t²=2(u²+w²),
    Q=s²+t²>0,              N=q(b)=2Q,

retain V146's invertible change `alpha=a·tau(u e1+w e5)`, all its signed
labels, and `alpha·c(alpha)=Q e0`. For `tau=(-1,delta,kappa)`, the literal
operator is

    B=-M_a tau L_b H L_bar(b)/N=P/Q,
    P=-t M_alpha tau(1,-delta,-kappa)
      +s kappa M_(h·alpha) tau(1,delta,-kappa).

Thus V146's `alphaOperator` is **2P**, not P. The scalar symmetric part is
exactly the V146 scalar `(-4t alpha0-4s kappa alpha4)/N`.

The first full 64×8 systems `C(B)i=flatten(B L_bar(i)-L_(B bar(i)))`
give the following exact results. Each system and a nonzero 6×6 minor are
stored, not only a rank assertion. Every operator is checked to satisfy
`B*B=I` with the physical D-adjoint.

| Outer `(s,u,t,w)` | `(delta,kappa)` and multiplier | Kernel | Scalar of `B+B*` |
|---|---|---|---|
| `(6/5,1,8/5,1)` | `(+,-)`, `a=(-e1+e5)/2` | `span(e0,e4)` | `-6/5` |
| same | `(-,-)`, `a=(e1+e5)/2` | `span(e0,e4)` | `8/5` |
| `(1,1,3,2)` | `(+,-)`, `alpha=e3+2e4` | `span(-e0/3+e4,2e0+e7)` | `2/5` |

For every basis vector i in these kernels the certificate checks the literal
ordered equality `L_j L_i=q(i)B`, `j=B bar(i)`, and `q(j)=q(i)`.
These samples motivated the subsequent symbolic identities; they do not prove
the universal result.

## Four uniform conic product identities

V146's kappa=- interior units have `xy=0` and
`z²+3x²+6y²=Q`. For each signed conic retain the following actual factors.
Every displayed **P=L_p L_v** is a polynomial identity for all real s,t and
conic labels, before the unit equation or nonzero assumptions are imposed.

| delta | alpha | p | v | `Gamma=gram(p,bar(v))` |
|---|---|---|---|---|
| + | `x e2+z e4` | `-x e2-z e4` | `t e0+s e4` | `3Qx²+t²z²` |
| + | `y e3+z e4` | `-z e0+y e7` | `-s e0+t e4` | `6Qy²+t²z²` |
| - | `z e0+x e6` | `-x e2+z e4` | `-s e0+t e4` | `3Qx²+s²z²` |
| - | `z e0+y e7` | `-z e0-y e7` | `t e0+s e4` | `6Qy²+s²z²` |

Here `gram(a,b)=q(a)q(b)-<a,b>²`. On each named conic,
`q(p)=q(v)=Q`, so these are actual equal-positive-physical-norm factors of
`B=L_p L_v/Q`, and `(i,j)=(v,p)` is one ordered pair. All coefficients
remain rational whenever the original data and conic labels are rational.
No root extraction or new conic selection is required.

For `Gamma>0`, the preserved V133 defect-plane law, in the exact form of
V144 `scaled_product_pair_iff`, gives the **complete** factor system:

    C(B)i=0 iff i=l bar(p)+k v,
    j=B bar(i),
    (L_j L_i)/q(i)=B   for every nonzero such i.

More explicitly set `sigma=sz` for delta=+ and `sigma=-tz` for delta=-.
The matching output and both physical norms are

    j=(k+2 sigma l/Q)p-l bar(v),
    q(i)=q(j)=Q(l²+k²)+2 sigma l k.

The certificate clears Q in these identities and checks every coordinate.
The denominator Q is nonzero on the stated outer domain. For `s,t!=0`,
Gamma is positive on every conic, including `z=0` and the common pure-z
endpoints `x=y=0`. The two conic labels and their overlap are retained;
this description does not replace their indexing or count the overlap once.

The scalar degeneration is also exact. On the unit conic, Gamma=0 occurs
for delta=+ precisely when `t=0` and the conic variable is zero, giving
`B=(z/s)I`; for delta=- it occurs precisely when `s=0` and the variable
is zero, giving `B=-(z/t)I`. These scalar ratios are ±1. Every i then solves
the factor system and `j=B bar(i)`; restricting to a two-plane would be false.
This includes all scalar degenerations in the rational classification below.

## The W and B4 boundaries are rank-one products

This section uses all full field-unit equations, not just their scalar
coordinate. Let `c0=t` on `s=0` or `c0=s` on `t=0`; thus `c0!=0`.
Write `G_ab=L_ea L_bar(eb)`. At each boundary, `B=P0/c0`.

For kappa=+ the admitted W boundary is `s=0,delta=+`, or
`t=0,delta=-`, with

    alpha=x e2+y e3+z e6+k e7,
    3(x²+z²)+6(y²+k²)=c0²,   xy+zk=0.

In rows `(1,5)` and columns `(3,6)`, its generator coefficient matrix is

    delta=+: [[x/2,k],[z/2,-y]],
    delta=-: [[z/2,-y],[-x/2,-k]].

Each determinant is `-(xy+zk)/2`. The nonzero unit norm excludes the zero
matrix. Hence it has rank one over the original coefficient field. Write
it `(A,B)ᵀ(C,F)` and retain all these labels. Explicitly:

    delta=+: (x,y,z,k)=(2AC,-BF,2BC,AF),
    delta=-: (x,y,z,k)=(-2BC,-AF,2AC,-BF).

Then

    p=A e1+B e5,    r=C e3+F e6,
    P0=L_p L_bar(r),
    q(p)q(r)=6(A²+B²)(2C²+F²)=c0²,    <p,r>=0.

For kappa=- the B4 boundary is `s=0,delta=+`, or `t=0,delta=-`.
The V146 coordinates are respectively
`alpha=x e2+y e3+z e4+k e5` and `alpha=z e0+k e1+x e6+y e7`, with

    z²+2k²+3x²+6y²=c0²,    zk+3xy=0.

In rows `(0,7)` and columns `(2,4)`, the coefficient matrices are

    delta=+: [[x,z],[k/3,-y]],
    delta=-: [[-x,z],[k/3,y]].

Each determinant is `-(zk+3xy)/3`. Again the rank is exactly one. Its
same-field labels give

    delta=+: (x,y,z,k)=(AC,-BF,AF,3BC),
    delta=-: (x,y,z,k)=(-AC,BF,AF,3BC),
    p=A e0+B e7,    r=C e2+F e4,
    P0=L_p L_bar(r),
    q(p)q(r)=(A²+6B²)(3C²+F²)=c0²,    <p,r>=0.

The rank-one assertion needs no generic pivot assumption: if a nonzero
2×2 matrix has determinant zero, choose any of its nonzero entries as a
pivot, take that column, and scale the corresponding row. Its other entry
is forced by the determinant. This gives rational labels for every rational
matrix, including all zero-row and zero-column cases.

For both W and B4, `gram(p,r)=c0²>0`. Therefore V144 applies without a
scalar exception and exhausts all inputs and their forced ordered outputs:

    i=l bar(p)+m bar(r),
    j=(-l q(p) r+m q(r) p)/c0,
    q(i)=q(j)=l² q(p)+m² q(r).

For nonzero `(l,m)` this is positive. All formulas preserve the original
norm; no normalization to a field norm or arbitrary average is used.

## B5: rational one-axis union and the scalar exception

For kappa=-, the remaining B5 boundaries are `t=0,delta=+` and
`s=0,delta=-`. Use the exact V146 alpha labels

    delta=+: alpha=p e0+r e1+x e2+y e3+z e4,
    delta=-: alpha=z e0+p e4+r e5+x e6+y e7.

Their equations are

    p²+2r²+3x²+6y²+z²=c0²,
    pr+3xy=0,   px+2ry=0,   py+rx=0.

The earlier V146 paper argument proves that over Q at most one of
`p,r,x,y` is nonzero. To retain its field scope: when p!=0, elimination
gives `x(p²-2r²)=0`; rational nonsquareness of 2 forces x=0, then y=r=0.
When p=0, the three pairwise products among r,x,y vanish. This argument is
not valid over R without the one-axis hypothesis. No exhaustive real B5
claim follows here.

The exact source identity is

    P0=(delta-dependent scalar)I+(p/2)G15+(r/3)G36+xG24+yG07,

where the scalar is z for delta=+ and -z for delta=-. Thus every rational
unit lies on one of the four retained conics `z²+d v²=c0²`:

| Nonzero label v | d | Entire factor-input plane |
|---|---|---|
| p | 1 | `span(e1,e5)` |
| r | 2 | `span(e3,e6)` |
| x | 3 | `span(e2,e4)` |
| y | 6 | `span(e0,e7)` |

To verify completeness without a generic kernel computation, write the
corresponding generator as `gamma v G_ab`. Set `v0=e_a` and
`p0=P0 bar(e_a)`. The certificate proves identically

    L_p0 L_v0=Daa P0,
    gram(p0,bar(v0))=Daa² d v².

For `v!=0` the Gram determinant is positive, and V144 yields exactly the
displayed input plane. The matching output is the unaltered formula
`j=P0 bar(i)/c0`; `P0*P0=(z²+d v²)I` proves `q(j)=q(i)`.
This includes z=0 and both signs of every nonzero label.

When all four axis labels are zero, z²=c0² and B is the scalar ±I. The
factor kernel is all eight coordinates and every nonzero rational i has
the unique matching `j=B bar(i)` with equal positive norm. Each conic's
scalar endpoint is retained as a labelled endpoint; no family multiplicity
or sign is canceled.

## Exhaustion and scope

V146 supplies all twelve scalar-adjoint strata. In the interior, kappa=+
has no admitted unit, while both kappa=- branches are covered by the four
conic products. At each nonzero s/t boundary, W, B4 and B5 above cover every
admitted branch; the remaining kappa=+ branch has no unit. V146's rational
u/w-axis exclusion is preserved. The balanced zero outer has Q=0 and is
outside the normalized domain, not a scalar exception.

Consequently **every rational scalar-adjoint full-field-unit negative-epsilon
operator in the V146 balanced full4 domain has actual rational ordered
equal-positive-norm factors**, with all solution directions and forced
outputs described above at paper scope. All four interior product identities
and W/B4 factorizations also hold over R with their displayed hypotheses.
B5 exhaustion uses the rational one-axis argument explicitly.

This is admission-to-representation of the specified operators. It does not
prove every full-profile collision has such a multiplier, nor prescribe
integral coefficients or membership in a particular original shell. No
lattice denominator bookkeeping or count experiment was started. Field signs,
conic signs, ordered history signs, actual height, prime-power labels and
arithmetic weights remain distinct. This classification supplies no estimate
for the original signed reader.

## Replay, review boundary, and next Lean theorem

Run `python3 .../discovery/certify.py`. It recomputes source-table identities,
all three full factor systems, four interior identities, four boundary
rank-one identities, eight B5 conic identities, full physical isometries,
Gram formulas, ordered outputs and input kernels, then byte-compares the
frozen certificate. `--output PATH` writes a separate replay. The certificate
hashes its six inspected source suppliers. `MANIFEST.json` freezes this new
discovery without modifying any previous release or `branch/` source.

The exact certificate is finite symbolic external evidence. The rank-one
coverage argument, rational B5 exhaustion and use of preserved universal
Lean suppliers remain a paper proof requiring independent review. No
external result is a Lean premise.

The root-selected next theorem is the four actual **interior** product laws,
same-field rational construction and exhaustive real two-plane/forced-output
law, including all signed conic endpoints and the original N=2Q scale.
The discovery task stops here; boundaries remain paper/external until a
separate Lean assignment and independent review. No successor is launched.
