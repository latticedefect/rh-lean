# Full balanced field-conjugated multiplier component

30 October 2026. **Paper arguments and exact external certificates.** These
claims are not promoted to Lean results by this file. The full-profile descent,
other Galois multiplier branches, arithmetic counting and the three RH
obligations are outside this assignment. Root separately formalizes selected
actual-object identities and studies rational norm-preserving reduction.

## Actual objects and complete result

Use the immutable original PB coordinates, octavian multiplication `starZ`,
ordinary field multiplication `fieldZ`, and physical lattice columns
`octB/12`. Write `L_v` for octavian left multiplication, `M_a` for ordinary
field multiplication, `h=e4`, `H=L_h`, and

    D=diag(1,2,3,6,1,2,3,6),  q(v)=vᵀDv,  X*=D⁻¹XᵀD.
    bar=diag(1,−1,−1,−1,−1,−1,−1,−1),
    c_K=diag(1,1,1,1,−1,−1,−1,−1).

Let `s,u,t,w` be rational (or real for the algebraic statements), and set

    b=(s,u,0,0,t,w,0,0),  U=u²+w²,
    s²+t²=2U,  b≠0,  N=q(b)=4U.

Consequently `U>0` and `(s,t)≠(0,0)`. The literal outer operator and inverse
are

    A_b=L_b H L_bar(b)/N=A0/N,
    A0=2t(uL_e1+wL_e5)−2sH(uL_e1+wL_e5),
    A_b⁻¹=−A_b,  B=M_a c_K A_b⁻¹=−M_a c_K A0/N.

The certificate also checks the unbalanced identity
`L_b H L_bar(b)=A0+(s²+t²−2U)H` over all parameter values. Nothing is inferred
from a normalized inverse at `b=0`.

Define `g3=u e3+w e7` and `g6=−w e2+u e6`. The entire kernel

    K_cK(b)={a : B+B* is scalar}

and its **field-unit**, not merely octavian-norm-one, locus are:

| Stratum | Unique kernel coordinates | Exact unit equations |
| --- | --- | --- |
| `s t≠0` | `a=x g3+y g6` | `3U(2x²+y²)=1` |
| `s=0,t≠0` | `a=x g3+y g6+z(u e0+w e4)+k(−w e1+u e5)` | `U(z²+2k²+6x²+3y²)=1`, `ky+xz=0` |
| `t=0,s≠0` | `a=x g3+y g6+z(−w e0+u e4)+k(u e1+w e5)` | `U(z²+2k²+6x²+3y²)=1`, `2kx+yz=0` |

These equations describe every rational point with rational parameters and
every real point with real parameters; there are no division-by-`u` or
division-by-`w` exclusions. All listed kernels actually satisfy `B+B*=0`.
Thus there is **no scalar field-unit B** in this `c_K` component: a scalar
skew-adjoint real operator is zero, whereas a field-unit multiplier and the
outer operator are invertible. This does not exclude scalar operators in
other Galois components.

Every point of each displayed field-unit locus is represented by actual
octavian factors, and its complete nonzero rational input set is one
explicit rational plane described below. This is a classification of the
specified operator `B`; it assumes no full-profile-to-semilinear converse.

## Uniform kernel proof, including all zero-coordinate strata

The exact 64-by-8 system flattens
`−M_a c_K A0+(−M_a c_K A0)*` after subtracting its `(0,0)` scalar entry.
For arbitrary parameter values it is row-equivalent, by **constant rational
row combinations in both directions**, to these eight equations:

    s(u a2+w a6)=0,       t(u a2+w a6)=0,
    s(−w a3+u a7)=0,      t(−w a3+u a7)=0,
    s(u a0+w a4)=0,       t(−w a0+u a4)=0,
    t(u a1+w a5)=0,       s(−w a1+u a5)=0.                 (K)

`CERTIFICATE.json` contains all entries of `C`, the reduced matrix `F`, and
constant matrices `P,Q` with the polynomial identities `F=PC`, `C=QF`.
Both directions are replayed symbolically. Hence no exceptional parameter
set is missed by a selected generic minor or sampled rank.

Since `(s,t)≠(0,0)`, the first four equations give
`(a2,a6)=y(−w,u)` and `(a3,a7)=x(u,w)`. Their coefficients are rational
when the vector and outer parameters are rational: take
`y=(−w a2+u a6)/U`, `x=(u a3+w a7)/U`. For `st≠0`, the remaining two
2-by-2 systems have determinant `U` and force `a0=a4=a1=a5=0`. When
`s=0`, they instead give `(a0,a4)=z(u,w)` and `(a1,a5)=k(−w,u)`.
When `t=0`, they give `(a0,a4)=z(−w,u)` and `(a1,a5)=k(u,w)`.
The displayed bases satisfy the full system identically, proving converses.

This covers `u=0`, `w=0`, `s=0`, `t=0`, and all their compatible
intersections. The impossible balanced stratum `s=t=0`, or `U=0`, forces
`b=0`; it is excluded only because the normalized operator is undefined.
No nonzero real balanced stratum is discarded by a rational-only argument.

Direct ordinary-field multiplication gives respectively

    a c_K(a)=3U(2x²+y²)e0,
    a c_K(a)=U(z²+2k²+6x²+3y²)e0+2U(ky+xz)e3,
    a c_K(a)=U(z²+2k²+6x²+3y²)e0+2U(2kx+yz)e2.

These are full eight-coordinate identities. In particular the boundary
cross equation is necessary; replacing it with `q(a)=1` would enlarge the
claimed unit locus incorrectly.

## Main plane and admission obstruction

For all real parameters, before balance or a unit condition, set

    d=−s e0+t e4,       v=−y e3+2x e6.

There is the all-input polynomial matrix identity

    −M_(x g3+y g6) c_K A0 = 2U L_v L_d.                    (F)

Under balance and the unit equation, therefore

    B=(1/2)L_v L_d,
    q(d)=2U,  q(v)=2/U,  <v,d>_D=0.

Both factors are nonzero and independent. For every rational `i≠0`, the
unique possible matching factor is `j=B bar(i)`, and

    L_j L_i/q(i)=B  iff  i∈span_Q(d,v).

An equivalent complete parametrization retains both real/rational labels:

    i=λd+μU v,       j=μ bar(d)+λU v,
    q(i)=q(j)=2U(λ²+μ²),       (λ,μ)≠(0,0).              (P)

The swap and two norm identities are checked modulo the balance and unit
polynomials, not at sample parameters. The complete plane implication uses
V133's verified defect theorem, as explained below.

The root supplied, and this certificate independently checks, the exact
rational admission reformulation

    3U(2x²+y²)=1  iff  U=r²+2ζ² for some rational r,ζ,
    r=U(y+2x),   ζ=U(y−x),
    x=(r−ζ)/(3U),   y=(r+2ζ)/(3U).                        (A)

Thus a main-stratum `c_K` branch requires the specific binary norm-form
condition on `U`; it is not automatically inherited from the outer balance
or from a real rotation to `w=0`. This is an exact equivalence of rational
point sets, not a density or prime-distribution claim.

For the prescribed actual outer `b=(1,1,0,0,3,2,0,0)`, `U=5`, `N=20`, so
the unit equation is `30x²+15y²=1` and has no rational solutions. Indeed
clearing a primitive denominator gives `30X²+15Y²=C²`, hence `5|C`.
Writing `C=5C1` and dividing by five gives `6X²+3Y²=5C1²`. Modulo five
this forces `X=Y=0` modulo five: the 25 residue pairs are certified, or use
that two is not a nonzero square modulo five. Then `X,Y,C` have a common
factor five, contradiction. This excludes this outer factor's rational
`c_K` branch only, not other Galois branches or all profile collisions.

Nonzero `w` does not always obstruct admission. From
`17=1²+4²=3²+2·2²` and `3²+5²=34`, choose

    (s,u,t,w)=(3,1,5,4),  U=17, N=68,
    (x,y)=(1/51,7/51),
    i=−9e0+15e4,  j=−7e3+2e6,  q(i)=q(j)=306.

The certificate checks the literal normalized operator equality, the field
unit, and all three original-lattice coefficient vectors. This fixed example
comes from the displayed norm identities; no parameter or shell scan was used.

## Boundary planes: complete rational factorization

For `s=0,t≠0`, let

    R_s = [[z/3, 2k/3], [y, −2x]].

The actual operator is exactly

    B=(t/2)[(z/3)L_e2 L_e3+(2k/3)L_e2 L_e6
             +y L_e4 L_e3−2x L_e4 L_e6].                 (S)

The unit cross equation is equivalent to `det R_s=0`. The unit scalar
equation makes `R_s≠0`; hence `rank R_s=1`. Factor it over the original
coefficient field as `R_s=p qᵀ`, with both column vectors nonzero. Put

    P=p0 e2+p1 e4,     Q=q0 e3+q1 e6.

Then `B=(t/2)L_P L_Q`. Conversely all such nonzero factorizations with
`q(P)q(Q)=4/t²` give exactly the boundary field-unit locus, with labels

    z=3p0q0,  k=(3/2)p0q1,  y=p1q0,  x=−p1q1/2.

The scalar norm equation follows from
`q(a)=U q(P)q(Q)/2`, using `U=t²/2`; the cross equation vanishes.
The exact input plane is `span_Q(P,Q)` and the output is forced by
`j=(t/2)P⋆(Q⋆bar(i))`.

For `t=0,s≠0`, instead put

    R_t = [[y, k/3], [−2x, z/3]].

Here

    B=(s/2)[yL_e3−2xL_e6+(k/3)L_e3 L_e7+(z/3)L_e6 L_e7]. (T)

Again the unit equations imply rank one and nonzero. A rational factorization
`R_t=p qᵀ` gives

    P=p0 e3+p1 e6,     Q=q0 e0+q1 e7,
    B=(s/2)L_P L_Q,
    y=p0q0,  k=3p0q1,  x=−p1q0/2,  z=3p1q1.

The complete unit locus is equivalently `q(P)q(Q)=4/s²`. The exact input
plane is `span_Q(P,Q)`, with `j=(s/2)P⋆(Q⋆bar(i))`.

The rank-one factorization does not adjoin square roots. For any of the
four nonzero pivots `R_ij`, set `p=R[:,j]`, `q=R[i,:]ᵀ/R_ij`.
The identity `R_ij R=R[:,j]R[i,:]` follows from `det R=0`; all four
patch identities are in the certificate. Thus even zero label coordinates
are covered. In both boundaries the factor supports are disjoint, so
`<P,Q>_D=0`; nonzero factors have positive norms and are independent.
Scaling the rank-one factorization changes neither operator nor plane.

## Why the displayed planes are exhaustive

For any nonzero input `i` and invertible specified operator `B`, evaluating
`L_j L_i/q(i)=B` at `bar(i)` forces `j=B bar(i)`. Multiplying on the right
by `L_bar(i)` makes the equation equivalent to

    B L_bar(i)=L_(B bar(i)).                              (D)

For any representation `B=c L_P L_Q` above, with `c≠0`, equation (D) is
V133's defect equation for `(P,bar(Q),bar(i))`. The factors have positive
Gram determinant, so its verified theorem gives
`bar(i)∈span_R(P,bar(Q))`, or `i∈span_R(bar(P),Q)`. In the main
factorization `P=v,Q=d`; in both boundaries `P` is purely imaginary.
This is precisely each plane stated above. Rational orthogonal projection
onto these rational independent vectors gives rational span coefficients.

Every unit multiplier acts isometrically for `D`: ordinary field
multiplication has `M_a*=M_cK(a)`, so `M_a* M_a=I` when
`a c_K(a)=1`; field conjugation is also an isometry. The actual normalized
outer operator is an isometry by octavian norm multiplicativity. Hence
`B*B=I`, and every forced output has `q(j)=q(i)>0`. These are algebraic
properties of the actual tables, not the general full-profile converse.
The literal collision operator is `L_j L_i A_b/q(i)=M_a c_K`.

## Original lattice and scope limits

On the outer four-coordinate slice the original inverse lattice matrix is

    S⁻¹b=(2s,4u,0,−6u,t,26u+2w,−s+16u,15u+w).

It gives the exact original membership condition
`s,t∈Z`, `2u,2w∈Z`, `u+w∈Z`. Half-integral `u,w` are retained. For any
represented rational pair the actual arithmetic condition is exactly
`S⁻¹i,S⁻¹j∈Z⁸`; no fixed-shell occupancy follows from rationality.

The certificate includes two boundary examples with half-integral outer
coordinates: `b=(0,1/2,0,0,1,1/2,0,0)`, multiplier
`a=(−e1+e5)/2`, pair `(i,j)=(e2,−e6)` of norm three; and
`b=(1,1/2,0,0,0,1/2,0,0)`, multiplier `a=(e1+e5)/2`, pair
`(i,j)=(e3,−e7)` of norm six. Both outers have norm two. Full original
integer coefficients, not just coordinatewise integrality, are checked.

No arbitrary common dilation is used as a coverage claim. All sign choices
in the parameters remain; a multiplier antipode or a field Galois sign is
not an external history sign. Factor order and parentheses remain literal.
No history, original weight, prime power, height, cutoff, multiplicity, or
the required coexisting positive and negative source components is removed.
No count, signed estimate, transfer estimate, or RH implication is obtained.

## Evidence, duplicate check, and handoff

The bounded read covered the saved V133 exact kernel/defect statements,
V134 complete three-coordinate certificate and reviewed full-quaternion
circle theorem, V135–V137 changed formalization declarations, and the V137
full-four-coordinate next target. V134's w=0 kernel is reused as its special
case; V137's three-coordinate representation is preserved. The new work is
the full `c_K` system, its exceptional s/t strata, rational admission and
complete represented directions, all at paper/external scope.

Run `python3 discovery/certify.py --check` from the V138 directory.
`MANIFEST.json` and `check_manifest.py` freeze/check authored evidence and
the exact inspected source hashes. The script reads no shell data and does
not import or execute an old experiment. The source tables are unchanged.
One initial JSON serialization failure concerned symbolic dictionary keys,
before certificate creation; it changed no mathematics or prior evidence.

No discovery process remains live. Root owns selected Lean formalization and
independent review scheduling. The next coverage work is formalization of
the complete kernel and boundary classification, plus separate original-lattice
arithmetic if needed. The general profile-to-semilinear converse remains a
separate Lean gap and is not a premise of any constructed-operator plane
claim here. Uniform actual-height transfer, the original-weight signed bound,
and exact moving-height gate-to-RH implication remain separate open claims.
