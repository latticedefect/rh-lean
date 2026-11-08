# V133 bounded collision discovery

2026-10-30. **Paper arguments and exact external rational certificates only.**
No Lean theorem, shell estimate, signed bound, or RH obligation is promoted here.
The dedicated coordinator was active before this task. Recovery passed
19 manifests / 824 unchanged files. Ownership is this discovery directory only.

## Result and boundary

There is a genuine direction restriction, rather than a shell-count pattern:
outside an explicitly defined proper algebraic exceptional locus of outer
factors, every represented twisted collision input belongs to the union of
two rational planes. One original norm-three outer factor lies outside that
locus, and its two planes are certified exactly below. The exceptional locus
cannot be omitted: identity-profile outer factors admit every input direction.
The argument uses V114's **paper** rational field-norm-preserver descent.
The elementary factorization-plane law in section 4 is a useful unconditional
actual-object Lean target that does not need that descent.

The exceptional locus is specified by ranks/minors, not fully classified into
all its represented components. No density, lattice count, growth exponent,
weighted cancellation, or every-height bound follows from this task.

## 1. Multiplier restriction for every rational outer factor

All coordinates are the original PB coordinates. Let
`D=diag(1,2,3,6,1,2,3,6)`, `q(x)=xᵀDx`, `L_x(y)=x⋆y`,
`M_x(y)=x y` for the separate ordinary field product, and
`X*=D⁻¹XᵀD`. Put `h=e4`, `H=L_h`, and, for rational nonzero b,

    A_b = L_b H L_bar(b) / q(b).

Thus `A_b*=-A_b`, `A_b²=-I`. The exact collision convention retained from
V132 is `Q R_j R_i A_b=Q`, for actual equal-positive-norm i,j. Its rational
operator `T=L_j L_i A_b/n`, where `n=q(i)=q(j)>0`, preserves both Q and q.
V114's field-norm factor argument gives

    T=M_a τ,       a c_K(a)=1,

where τ is one of the eight rational Galois sign maps. This step remains
paper, including the identification of the concrete field product with its
eight embedding factorization. The four linked quadratic-form sign systems
of TARGET are equivalent at the preserved paper scope.

Polarization of actual octavian inverse multiplication gives

    (L_j L_i)+(L_j L_i)* = 2 <j,bar(i)>_D I.

Consequently the multiplier belongs to the explicitly linear space

    K_τ(b) = { a : (M_a τ A_b⁻¹)+(M_a τ A_b⁻¹)* is scalar }.

It is represented by a 64×8 rational matrix C_τ(b): flatten
`X+X*−(X+X*)₀₀ I` for each coefficient basis multiplier. Multiplying by
q(b) makes every coefficient a quadratic polynomial in b.

Let `τ_H=diag(1,1,-1,-1,1,1,-1,-1)`, so `H=M_h τ_H` exactly.
For every b, `1∈K_id(b)`. Also `h∈K_τH(b)`, because the already proved
V124 unit intertwining gives

    H A_b⁻¹ = L_unitJ(b) L_bar(b) / q(b).

Define E to be the union of the following eight rank-drop loci:

    rank C_id(b)<7;       rank C_τH(b)<7;
    rank C_τ(b)<8 for each of the other six τ.

Each condition is the vanishing of all maximal minors of the corresponding
polynomial matrix, so E is algebraic. Section 2 gives a rational original
lattice point where none of these rank drops occurs, proving E is proper.
This is a symbolic rank-locus argument, not inference from sampled ranks.

For every rational b outside E the only possibilities are

    τ=id, a=±1;           τ=τ_H, a=±h.

Indeed the two kernels are their known one-dimensional subspaces, the other
six are zero, and the field-unit equation fixes the coefficient to ±1.
Hence `L_j L_i/n` is one of `±A_b⁻¹, ±H A_b⁻¹`.
Section 4 then restricts i to the two factorization planes, with scalar
factorization exceptions retained as described next.

Here is an explicit description for nonexceptional b. Write
`b=s·1+t·h+v`, with `v0=v4=0`, `r=q(v)` and
`α=s²+t²−r`. Necessarily `r>0` and `s²+t²>0` outside E; otherwise
`A_b=±H`, its profile is the identity, and the τ_H factorization is scalar.
The two admitted-direction planes are

    P₀(b)={x·1+y·h+z·v : 2s x−2t y+α z=0},
    P_H(b)=span_Q{s·1−t·h, v}.

To check the first description directly, Clifford anticommutation gives
`q(b) A_b=αH+2tL_v−2sH L_v`. For
`c=x·1+y·h+z·v`, the coefficient of `H L_v` in
`q(b) A_b L_c` is `αz−2ty−2sx`. Its vanishing makes the result a single
left multiplier. This gives a two-dimensional subspace of the factorization
kernel; section 4 proves that kernel has dimension exactly two. Conjugating
c gives P₀. The second description follows from
`H A_b⁻¹=L_unitJ(b)L_bar(b)/q(b)` and section 4.

This proof retains all b in E as exceptions. For example, b=1 has A_b=H
and Q A_b=Q; every nonzero rational or actual lattice i then has the
same-norm matching factor j=bar(i). Thus an unconditional sparsity claim
for every outer factor would be false. Classification within E is open.

## 2. A complete all-direction restriction for one actual outer factor

Choose the original lattice coefficient vector `(1,1,0,0,1,0,0,0)`.
Its physical vector is

    b=(1/2,1/4,0,1/4,1,-1/4,1/2,1/4),   q(b)=3.

The identity-profile exception does not apply: exactly
`Q(1)=1` and `Q(A_b 1)=73/729`.

`one_kernel.py` parses the original `starZ` and `fieldZ` tables, constructs
the eight entire rational systems, and saves all their entries and explicit
nonzero minors in `one_kernel.json`. In label order `(sqrt2,sqrt3,i)`,

| τ | kernel | maximal-minor determinant |
|---|---|---|
| (+,+,+) | span(1) | −192 |
| (+,+,−) | 0 | 74240/9 |
| (+,−,+) | span(h) | −832/3 |
| (+,−,−) | 0 | 6784/3 |
| (−,+,+) | 0 | 512/27 |
| (−,+,−) | 0 | 12800/3 |
| (−,−,+) | 0 | −256/9 |
| (−,−,−) | 0 | 20000/9 |

For every positive equal-norm rational i,j satisfying the target collision,
the input i therefore satisfies all five linear equations

    i2=0,  i3=i1,  i5=−i1,  i6=2i1,  i7=i1,

and one of

    i0=2i4+2i1,           2i0+i4=0.

The two planes are respectively spanned by

    (2,0,0,0,1,0,0,0), (2,1,0,1,0,−1,2,1),
    (−1/2,0,0,0,1,0,0,0), (0,1,0,1,0,−1,2,1).

The file also stores each complete factorization system
`B L_bar(i)−L_(B bar(i))=0`, its two kernel vectors, and a nonzero 6×6
minor, for B=A_b⁻¹ and B=H A_b⁻¹. Thus this fixed-b paper consequence
does not depend on an extrapolated dimension computation. It is valid over
all rational input directions, with the actual lattice restriction imposed
afterward. Not every rational plane point is asserted to have an integral
matching j at a prescribed shell.

## 3. A decisive failure of direct linear positive certificates

`quadratic_certificate.py` forms every coefficient of the three linked-sign
matrix residuals, plus q(j)−q(i), as 109 linear rows on the separate 36-entry
quadratic states of i and j. The ranks are 52,52,55,55 for the four signs.
None of the individual plane-annihilator squares, their tested positive sum,
or q(i) lies in the residual row space.

There is a structural reason, stronger than these failed targets. Both
quadratic-state maps kill the positive-definite isotropic state `D⁻¹`, while
the norm row has value 8 on either side. Thus `(P_i,P_j)=(D⁻¹,D⁻¹)` solves
the linear residual system for every sign pair. The script verifies these
equalities exactly. If a row combination were a nonzero positive semidefinite
quadratic expression in i,j, evaluation on these positive-definite states
would be strictly positive, contradicting its zero residual value.
Consequently no nonzero PSD certificate from **linear combinations** of these
residuals alone can prove the plane law. Rank-one realization matters.
This does not exclude certificates using polynomial multipliers, rank-one
minors, or other nonlinear facts. It does not reject the collision law.

## 4. Universal factorization-plane law and first useful Lean target

For arbitrary real actual vectors a,b,c, define the operator defect

    D(a,b,c)=L_a L_bar(b) L_c−L_(a⋆(bar(b)⋆c)).

Use the D-weighted Hilbert–Schmidt norm, so
`||X||²_HS=Tr(X*X)`. Then the candidate **paper identity** is

    ||D(a,b,c)||²_HS = 16 det Gram_D(a,b,c).                 (G)

This is an actual multiplication identity with arbitrary real vectors.
It is distinct from the profile criterion and carries no lattice enumeration
premise. Root independently discovered/checked its tensor identity and is
handling formalization in the separate structural/formalization ownership.

Here is an independent explanatory proof. Put U=L_a L_bar(b) L_c and
`d=U1`. Norm multiplicativity gives
`||U||²_HS=||L_d||²_HS=8 q(a)q(b)q(c)`. The actual left-multiplication
trace identity is

    Tr(L_bar(c)L_b L_bar(a)L_d)
      =8(<b,c><a,d>−<a,c><b,d>+<c,d><a,b>).

It follows by multilinearity and the original basis anticommutation/trace
identities (and is a suitable small polynomial Lean supplier). The inverse
and polarized inverse identities give

    <a,d>=q(a)<b,c>,
    <c,d>=q(c)<a,b>,
    <b,d>=2<a,b><b,c>−q(b)<a,c>.

For the second, use the scalar symmetric part of `L_a L_bar(b)`; for the
third, move its adjoint across the inner product and use
`b⋆(bar(a)⋆b)=2<a,b>b−q(b)a`. Expanding
`||U−L_d||²_HS` now yields precisely 16 times the 3×3 Gram determinant.

Since the norm is positive definite, (G) implies the exact classification

    {c : L_a L_bar(b) L_c=L_(a⋆(bar(b)⋆c))}
       = span_R{a,b},                 if a,b are independent;
       = all R^8,                    if a,b are dependent.

The dependent case follows directly because `L_a L_bar(b)` is scalar.
For independent a,b, the Gram determinant vanishes exactly when c is in
their span. Rational a,b,c give rational span by solving the nonsingular
2×2 Gram system. This is the precise exceptional case of the universal
factorization-plane law; the additional outer-profile exceptional set E
remains separate.

A useful intended-object Lean sequence is: prove the trace identity and
(G) for the existing actual star/norm; prove defect zero iff Gram zero;
then prove the independent-plane/dependent-full-space alternatives.
These are unconditional universal constraints. Connecting every full
profile collision to the finite multiplier branches still requires the
field-norm-preserver proof or a different direct rank-one argument.

## Scope, provenance, and handoff

Read exact TARGET/ASSESSMENT, V114 COLLISIONS, V132 inspect_profiles and
CRITERION_SCOPE, V124 UnitCompensation, and the original multiplication
source. Scoped searches covered V114–V132 collision/Clifford/stabilizer/
kernel declarations plus a bounded broader text search. The V114 ordinary
four-line theorem and V124 unit intertwining are reused, not new claims.
No prior snapshot or original corpus file was edited. No web survey, shell
scan, height samples, or statistical inference was performed.

All external history signs, both orders, factor labels, multiplicities,
nonprimitive histories, prime powers, actual heights and original arithmetic
weights stay intact. The Galois labels above are not those history signs.
Common dilation is automatic and supplies no new quantitative law.

Reproduce the one bounded symbolic system with

    python3 lattice-graph/research/novel-V133-collision-laws-2026-10-30/discovery/quadratic_certificate.py

This calls one_kernel and checks exact matrix identities, kernels, minors,
and row-space targets; it does not access or enumerate cached shells.
`MANIFEST.json` freezes the authored sources/results and inspected source
hashes. `python3 .../discovery/check_manifest.py` checks those hashes.
No discovery jobs remain live. Root owns integration and any proof review.
The exact next action is the universal actual-defect Lean proof and review;
the paper collision descent and exceptional outer-profile classification
must remain explicitly open until separately formalized.
