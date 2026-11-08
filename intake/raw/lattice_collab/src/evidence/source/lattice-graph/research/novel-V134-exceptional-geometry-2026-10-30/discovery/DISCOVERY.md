# Balanced three-coordinate exceptional component

2026-10-30. **Paper argument and exact external symbolic certificates.**
No new Lean theorem or completed profile classification is claimed here.
The profile-to-semilinear descent is the existing V114/V133 paper dependency;
V133's unconditional actual multiplication/Gram/kernel theorem is already Lean
verified. Root independently handles the broader quaternion component and its
new Lean statements. This directory owns only the bounded component below.

## Exact domain and result

Use the original PB basis `e0,...,e7`, `h=e4`, actual octavian left operators
`L_x`, ordinary field operators `M_a`, and `D=diag(1,2,3,6,1,2,3,6)`.
Octavian conjugation is `bar`; ordinary field conjugation is `c_K`.
The Galois label `(ε,δ,κ)` acts diagonally as
`(1,ε,δ,εδ,κ,κε,κδ,κεδ)`.

Take rational parameters

    b=s e0+u e1+t h,      s²+t²=2u²,      u≠0.
    N=q(b)=4u²>0,         r=2tu,           z=−2su.

Then `s,t,r,z` are all nonzero: for example, `s=0` would make
`(t/u)²=2`, impossible over the rationals. The actual outer operator is

    A_b=L_b H L_bar(b)/N=A0/N,
    H=L_h,               A0=r L_e1+z H L_e1,
    N²=2(r²+z²).

The wider initial family has the exact formula
`L_b H L_bar(b)=(s²+t²−2u²)H+rL_e1+zHL_e1`.
The selected balanced component is nonidentity: for `w=e0+e2`,

    N^8 [Q(A_b w)−Q(w)]
      =6144 r²z²(r⁴+8r²z²+z⁴)>0,       Q(w)=16.

Here `Q` is the original homogeneous degree-eight field norm. This degree is
why the clearing factor is `N^8`, not `N^4`. No sampled-profile inference is
used. For `b=e0+e1+h`, `N=4`, the two values are `Q(w)=16` and `Q(A_b w)=256`.

For this component the eight complete scalar-symmetric multiplier kernels

    K_tau={a : M_a tau A_b^{-1}+(M_a tau A_b^{-1})* is scalar}

are exactly as follows. All spans are rational when the factor is rational.

| Galois label | Complete kernel | Field-unit condition / outcome |
|---|---|---|
| `( +,+,+ )` | `span(e0,h)` | `a=x e0+y h`, `x²+y²=1` |
| `( +,+,− )=c_K` | `span(e3,e6)` | `a=x e3+y e6`, `6x²+3y²=1` |
| `( +,−,+ )=tau_H` | `span(e0,h)` | `a=x e0+y h`, `x²+y²=1` |
| `( +,−,− )` | `span(e2,e7)` | `a=x e2+y e7`, `3x²+6y²=1` |
| `( −,+,+ )` | zero | no field unit |
| `( −,+,− )` | `span(e2,e3,e5)` | no rational field unit |
| `( −,−,+ )` | zero | no field unit |
| `( −,−,− )` | `span(e1,e6,e7)` | no rational field unit |

These are uniform identities for every `r*z≠0`, not generic ranks extrapolated
to the component. `CERTIFICATE.json` stores every entry of all eight 64-by-8
systems. For each omitted coordinate it stores a constant rational row
combination equal to either `r a_k` or `z a_k`. Thus every omitted coordinate
vanishes throughout the stated domain; the displayed basis columns vanish
identically and prove the converse. No division by a prospective minor is
hidden, and no shell data are read.

## Actual representation and the exact input planes

Every field-unit multiplier in each of the first four rows is represented.
The following identities hold as polynomial matrix identities over the reals
for **all** `r,z,x,y`, before any norm or nonzero hypothesis:

    −M_a tau A0 = L_v L_d.

| label | `d` | `v` |
|---|---|---|
| identity | `−r e0+z h` | `x e1+y e5` |
| `tau_H` | `z e0+r h` | `y e1−x e5` |
| `c_K` | `z e0+r h` | `−y e3+2x e6` |
| `(+,−,−)` | `−r e0+z h` | `x e3+2y e6` |

On its respective unit conic, every row has

    q(v)=2,     q(d)=r²+z²=N²/2,     <v,d>_D=0.

In particular `v,d` are nonzero and independent, including `x=0` or `y=0`
where those endpoints exist. Put

    B=M_a tau A_b^{-1}=L_v L_d/N.

For every rational nonzero input `i`, define `j=B bar(i)`. Then

    L_j L_i/q(i)=B       iff       i∈span_Q(d,v).

For all these inputs `q(j)=q(i)>0`, and the ordered collision operator is

    L_j L_i A_b/q(i)=M_a tau.

**Proof of completeness of the direction statement.** Multiplying the target
operator identity on the right by `L_bar(i)` gives the necessary and sufficient
condition `B L_bar(i)=L_(B bar(i))`. The polynomial representation makes this
the V133 defect equation for `(v,bar(d),bar(i))`, up to the nonzero factor
`1/N`. V133's verified theorem says its exact real kernel is
`bar(i)∈span_R(v,bar(d))`; after octavian conjugation this is
`i∈span_R(d,v)`, since `bar(v)=−v`. Independence follows from the displayed
orthogonality and positive norms, so there is no exceptional scalar case
inside this rational component. Rational coefficients in the span follow by
the rational nondegenerate Gram projection. Norm multiplicativity gives
`B*B=I` and hence `q(j)=q(i)`.

Conversely every positive equal-norm rational collision has one of these
four multipliers and input planes **at the existing paper descent scope**:
V114/V133 full-profile descent gives `M_a tau` and `a c_K(a)=1`; the complete
eight-kernel calculation and the rational exclusions below leave these four
rows. Its right factor forces `j=B bar(i)` and the verified V133 law gives the
plane condition. This paragraph is not an unconditional Lean profile theorem.

The extra possibilities are a conic-indexed family of planes, not merely the
two planes obtained from the generic multipliers `±1,±h`. The conic parameters
remain labels. No rational square-root is silently adjoined to replace that
family by every rational direction of a three-dimensional subspace.

## Rational exclusions and all degenerate boundaries

In the sixth row write `a=x e2+y e3+w e5`. Its exact field-unit product is

    a c_K(a)=(3x²+6y²+2w²)e0+6xy e1.

Thus `xy=0`; either `3x²+2w²=1` or `6y²+2w²=1`. Neither has rational solutions.
Indeed a primitive common-denominator triple would satisfy
`3k X²+2W²=C²`, for `k=1` or `2`. Modulo three, `W,C` are divisible by three;
the original equation then makes `X` divisible by three, a contradiction.

In the eighth row write `a=x e1+y e6+w e7`. Its unit product is
`(2x²+3y²+6w²)e0+6yw e1`. Again `yw=0`, and the same two impossible forms
result. This rational obstruction is essential: these kernels do contain
real field-unit points, and no claim excludes those real multipliers.

The two surviving noncircular conics are nonempty rationally: `x=y=1/3`
lies on each. Their individual coordinate-zero endpoints are irrational.
For the circular rows all four endpoints `(±1,0),(0,±1)` are retained, and
both antipodal multipliers are distinct labels with their corresponding `j`.

The component condition plus `u=0` forces `b=0`, where `A_b` is undefined;
this does not describe a positive outer shell. The input `i=0` has `j=0`
and satisfies the unnormalized polynomial identities, but is explicitly
outside the positive-norm normalized collision statement.

For the **real** balanced family, the axes `r=0` or `z=0` can occur; they are
excluded by rationality above, not forgotten exceptions. On these axes
`A_b` is a field-norm-preserving semilinear map, because

    L_e1=M_e1 tau_(−,−,−),
    H L_e1=M_e5 tau_(−,+,−).

The normalized coefficient has field-unit norm. Therefore `B=I` and `j=bar(i)`
give every input direction, and `B=−I` gives `j=−bar(i)`. The eight-kernel
table with `r*z≠0` is not asserted on these axes. The four polynomial
representations remain valid there, but do not exhaust their extra scalar
branches. In the initial unbalanced rational family, `u=0` or `s=t=0`
also gives `A_b=±H`; these known identity-profile cases are not reclassified.

## Actual lattice representation, signs, and arithmetic scope

Rationality alone is not membership in a prescribed original shell.
Let `S` have columns `octB(k)/12` from the immutable original table.
For a rational direction `i` and the forced `j=B bar(i)`, actual lattice
membership is exactly `S^{-1}i,S^{-1}j∈Z^8`; the common norm is retained.
For rational `b`, its own membership similarly requires `S^{-1}b∈Z^8`.
A common integral dilation makes any particular rational pair a lattice pair,
but changes its norm by the square of that dilation. This automatic
homogeneity observation is not new arithmetic control or fixed-shell coverage.

Four explicit witnesses use the actual norm-four outer factor
`b=e0+e1+h`, whose original integer coefficients are
`(2,4,0,−6,1,26,15,15)`. The certificate records original integer coefficients
for both factors and checks literal `L_j L_i/q(i)=B` exactly:

| label / multiplier | `i` | `j` | common norm |
|---|---|---|---:|
| identity / `(3+4h)/5` | `−10e0−10h` | `6e1+8e5` | 200 |
| `tau_H` / `(3+4h)/5` | `−10e0+10h` | `8e1−6e5` | 200 |
| `c_K` / `(e3+e6)/3` | `−2e0+2h` | `−(2/3)e3+(4/3)e6` | 8 |
| `(+,−,−)` / `(e2+e7)/3` | `−6e0−6h` | `2e3+4e6` | 72 |

These are existence witnesses, not a shell enumeration or primitive-pair
classification. Every original input index, both external history signs,
factor labels and multiplicities remain separate. The Galois signs and
coordinate antipodes above are not substitutes for external history signs.
The literal order is `j⋆(i⋆(A_b y))`; no reverse-order conclusion is inferred.
No arithmetic weight, prime power, cutoff or real-height variable is removed
or estimated. A profile identity preserves the corresponding exact profile
readout, but this result supplies no signed estimate or uniform height bound.

## Duplicate screen, evidence, and next action

Read V133 `NEXT_TARGET.md`, `discovery/DISCOVERY.md`, `one_kernel.py` as source
only, V114 `collisions/COLLISIONS.md`, V124 `UnitCompensation.lean`, original
`Octavians24.lean`, and the V114–V133 bounded collision/exceptional/kernel search.
The previous fixed quaternion/identity planes, V124 unit intertwining, V133
Gram law and generic exceptional-rank setup are reused. The new item is the
complete represented rational multiplier/plane classification on this balanced
nonidentity component. No old script was executed or frozen evidence modified.

`component.py` reads the original star/field tables into exact SymPy matrices.
`certify.py` checks all eight uniform row certificates, four all-variable
factorizations, nonidentity witness, and four actual-lattice pairs.
`CERTIFICATE.json` records their complete reproducible external data.
Run `python3 .../discovery/certify.py` to compare a fresh result to the frozen
JSON without rewriting it. `check_manifest.py` verifies frozen hashes.

The exact next action is independent semantic review of this bounded paper/
external component. Root's broader balanced-quaternion continuous-circle Lean
proof is separate and may reuse the multiplication mechanism. A later full
eight-branch Lean theorem still needs these uniform kernel certificates,
rational field-unit exclusions, and the separate profile-to-semilinear bridge.
No discovery jobs remain live after certification. No count exponent, complete
shell sum, signed bound, actual-height transfer, or RH implication is supplied.
