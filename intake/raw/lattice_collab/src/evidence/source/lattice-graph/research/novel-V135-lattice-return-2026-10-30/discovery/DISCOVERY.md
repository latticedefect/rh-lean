# Primitive circle denominator law on the actual balanced three-coordinate family

2026-10-30. **Paper argument and exact external certificate.** This document
does not claim a completed Lean theorem. Root and the separate formalizer own
the Lean coordinate, lattice and primitive arithmetic statements. The result
below is an original-lattice return classification on the selected V134
represented family, not a classification of arbitrary profile collisions.

## Exact statement

Use the original physical lattice

    L = { sum c_k * octB(k)/12 : c_k ∈ Z },

the actual octavian product ⋆ and the V134 operator convention

    h=e4,  O_b(v)=b⋆(h⋆(bar(b)⋆v)),  A_b=O_b/q(b),  B=M_a A_b.

Thus `B A_b = −M_a`. V134 discovery used `M_a A_b⁻¹=−B` in its
identity row; its output signs cannot be copied into this convention.

Let

    b=s e0+u e1+t h ∈ L,  b≠0,  s²+t²=2u².
    a=(P+Qh)/D,  P,Q,D∈Z,  D>0,
    P²+Q²=D²,  gcd(P,Q)=1.

This includes every rational unit-circle multiplier, all signs and all four
endpoints. The lattice premise is equivalent to `s,t,u∈Z` on this slice.
Set

    d=gcd(s,t)>0,  U=|u|/d∈Z_{>0},  δ=gcd(D,U),
    A=D/δ,  C=U/δ,  m=D/(dδ).

Balance implies `d|u`; this is proved below. For arbitrary real λ,μ, define

    i=(λt, μuP/D, 0,0, λs, μuQ/D, 0,0),
    j=(μt, λuP/D, 0,0, −μs, λuQ/D, 0,0).

The forced-output swap gives `j=B(bar(i))`. The exact arithmetic law is

    i∈L and j∈L  iff  (λ,μ)=m(k,l) for unique k,l∈Z.             (1)

The positive-norm pairs are exactly the parameters `(k,l)≠(0,0)`. They satisfy
the literal represented operator identity `L_j L_i/q(i)=B`, and their norms
are exactly

    q(i)=q(j)=2*lcm(D,U)²*(k²+l²).                             (2)

Here the outer norm is `q(b)=4u²`; it has not been identified with the return
norm or omitted from the operator. V134's denominator-free swap explains why
the denominator in (1) is controlled by primitive integer content and the
circle denominator, rather than by an uncancelled factor `q(b)`.

The exponent of a prime p in the primitive integer coarsening A is

    v_p(A)=max(0, v_p(D)−v_p(U)).                              (3)

The minimal positive pair norm has valuation

    v_p(2)+2*max(v_p(D),v_p(U)).                               (4)

The result does not only provide a convenient common dilation: it is a
necessary-and-sufficient mesh and gives every allowed norm on this plane.
In particular its converse excludes all smaller parameter steps. Removing
outer content d is harmless here because the complete input/output arithmetic
has been calculated; no general primitive-shell replacement is asserted.

## Proof from the original basis

Write S for the matrix whose columns are `octB(k)/12`. Direct inversion of
the immutable original matrix gives, on the four-coordinate quaternion slice,

    S⁻¹(s,u,0,0,t,w,0,0)
      =(2s,4u,0,−6u,t,26u+2w,−s+16u,15u+w).                  (5)

The coefficients in (5) are all integers exactly when

    s,t∈Z,  2u∈Z,  u+w∈Z.                                  (6)

For necessity, `2u=4u+(−6u)` up to sign is an integer; then `16u`
is integral and the seventh coefficient forces s integral. The last
coefficient minus `14u` forces `u+w` integral. Conversely all eight
expressions in (5) are integer combinations of `s,t,2u,u+w`. Setting w=0
gives precisely `s,t,u∈Z`.

On the selected slice, V134's represented plane is exactly the displayed
λ,μ family: `bar(leftFactor(s,t))=2(t,0,0,0,s,0,0,0)` and
`rightFactor(u,0,P/D,Q/D)=(0,uP/D,0,0,0,uQ/D,0,0)`.
The two generators are nonzero and supported in disjoint coordinate sets.
The balanced swap, independently checked by the source-table certificate, is
`B(bar(i))=j`; its hypotheses are balance, `q(b)>0`, and the circle equation.
It is consistent with the already verified V134 represented-plane theorem.

The primitive circle has D odd: reducing the circle equation modulo four
would otherwise force P and Q both even. Consequently P,Q have opposite
parity and P+Q is odd. Also

    gcd(2P,P+Q)=1.                                           (7)

An odd common prime would divide P and Q, and 2 does not divide P+Q.
No division by P or Q occurs, so (7) includes every endpoint.

For any real r, the elementary integer Bezout criterion gives

    rs,rt∈Z                  iff rd∈Z,
    2rP,r(P+Q)∈Z            iff r∈Z.                         (8)

Combining (6) and (8), the input alone obeys

    i∈L iff λd∈Z and μu/D∈Z;                                (9)

the output alone obeys

    j∈L iff μd∈Z and λu/D∈Z.                               (10)

This is where the simultaneous return forces a square mesh, rather than the
rectangular lattice for inputs alone.

To prove `d|u`, for any prime p write a=`v_p(d)` and b=`v_p(u)`.
Since d divides both s and t, balance implies

    2a ≤ v_p(2)+2b.

For odd p this gives a≤b directly; for p=2 the same follows because a,b are
integers. Thus d divides u. This proof is an ordinary integer argument and
has no fixed-norm-two or norm-three assumption. It also proves that
`gcd(s/d,t/d)=1` is compatible with the primitive normalized balance.

By (9) and (10), let λ=k₀/d and μ=l₀/d with k₀,l₀ integers. The remaining
conditions are

    D | (u/d)k₀ and D | (u/d)l₀.

Divide D and |u|/d by their gcd δ. Euclid's lemma for the coprime integers
`A=D/δ` and `C=U/δ` says precisely A divides k₀ and l₀. This proves both
directions of (1). Norm evaluation uses disjoint supports, circle and balance:

    q(i)=q(j)=2u²(λ²+μ²)
             =2(UD/δ)²(k²+l²).

Since `UD/δ=lcm(D,U)`, this proves (2). Formulae (3) and (4) are its exact
prime-power versions, not estimates or statements only about squarefree data.

## Return index, primitive pairs, and branches

For fixed b and a, the input-only lattice (9) has λ-step `1/d` and μ-step
`D/|u|`. The simultaneous-return sublattice has step m in both directions.
Its exact finite index in the input-plane lattice is

    (D/δ)*(U/δ).                                             (11)

This index is a property of this represented two-plane, not a shell count or
an asymptotic count for all exceptional components. The minimum in (2) is
attained by `(k,l)=(±1,0),(0,±1)`; no claim of complete-shell occupancy follows.

Call a pair jointly primitive if no integer r>1 divides all original integer
coefficients of both i and j. Under (1), joint primitivity is equivalent to
`gcd(k,l)=1`: dividing both i,j by r is again a represented forced pair, and
(1) requires k/r,l/r to be integers. This is not the assertion that each
factor separately is primitive.

The formula depends on the circle denominator D but not on its coprime
numerators P,Q within this three-coordinate family. Both signs of P,Q and
all `(k,l)` remain labelled; different multipliers are not identified merely
because their norm spectra agree. Original external positive and negative
histories, factor labels, order and multiplicities remain independent labels.
Nothing is canceled, averaged, selected, or reweighted by (1).

## Exact examples and the four-coordinate scope boundary

These are selected checks of the formula, not a scan or a proof by samples.

| (s,u,t) | (P,Q,D) | d | δ | λ,μ mesh | minimum pair norm |
|---|---|---:|---:|---:|---:|
| (1,1,1) | (3,4,5) | 1 | 1 | 5 | 50 |
| (1,5,7) | (3,4,5) | 1 | 5 | 1 | 50 |
| (1,5,7) | (7,24,25) | 1 | 5 | 5 | 1250 |
| (7,13,17) | (3,4,5) | 1 | 1 | 5 | 8450 |
| (31,25,17) | (7,24,25) | 1 | 25 | 1 | 1250 |
| (161,125,73) | (7,24,25) | 1 | 25 | 1 | 31250 |
| (3,15,21) | (7,24,25) | 3 | 5 | 5/3 | 1250 |

The certificate records all original coefficients and checks the literal
8-by-8 operator identity on these pairs, a signed example, all four circle
endpoints and deliberately nonreturning input examples.

For the larger four-coordinate family, set `A₀=2u`, `C₀=2w`; these are
integers of the same parity by (6). Define

    K=A₀P−C₀Q,
    H=((P+Q)A₀+(P−Q)C₀)/2,
    G=gcd(Ds,Dt,K,H)>0.

The same Bezout argument gives the full content criterion

    i,j∈L iff λ,μ∈(D/G)Z.                                   (12)

Balance and the circle law give the norm
`(s²+t²)(D/G)²(k²+l²)`. Thus the claimed minimum in the following boundary
examples follows from this paper argument; the finite certificate establishes
attainment and does not establish minimality by enumeration.

In terms of the integer B₀=u+w, the map `(A₀,B₀)↦(K,H)` has matrix

    [[P+Q,−2Q],[Q,P−Q]],  determinant D².

Hence, at any prime not dividing D, this transformation is invertible over
the local integers and the valuation of G is exactly
`v_p(gcd(s,t,A₀,B₀))`. New denominator cancellation is confined to primes
dividing D. At those primes it can depend on numerator orientation. This
is the limitation on replacing (12) by the three-coordinate lcm formula.

For example, the single original-lattice outer factor

    b=(0,1/2,0,0,5,7/2,0,0),  q(b)=50

with `(P,Q,D)=(3,4,5)` has `K=−25,H=0,G=25`, mesh `1/5` and minimum
pair norm 1. With `(P,Q,D)=(3,−4,5)`, it has `K=31,H=24,G=1`, mesh 5
and minimum pair norm 625. The source-table certificate verifies both exact
represented pairs. Thus a denominator-and-outer-norm-only formula does not
extend to the entire four-coordinate family. Both branches are admissible.

## Source reconciliation, evidence, and remaining work

The bounded duplicate search covered the V114, V125–V127, V133 and V134
reports, Lean sources and discovery scripts for primitive, denominator,
Gaussian, Pythagorean, balanced-lattice, content-gcd and circle-return terms.
It found the earlier V125 profile denominator/Bezout argument and the V127
original coefficient/frame suppliers, but no saved varying-norm vector-return
mesh or norm-spectrum law for this selected plane. This is a local source
reconciliation, not a claim of worldwide novelty.

V125 concerns complete-profile integrality under positive-shell/coprime norm
hypotheses, not membership of the forced vector j in L. V126 outer extraction
retains its coprimality premises. V127 norm-two/three/six and residue statements
retain their exact norm and all-input hypotheses. None is silently extended
here. The new argument instead uses the original basis, the verified V134
represented plane and the explicit integer calculation (5)–(10).

Run

    python3 lattice-graph/research/novel-V135-lattice-return-2026-10-30/discovery/certify.py

for a read-only exact replay of `CERTIFICATE.json`. It reads the immutable
original source table, checks S and S⁻¹ symbolically, reduces all eight swap
residuals modulo the balance and circle equations, and checks 14 selected
positive pairs by exact rational matrix arithmetic. It reads no shell cache.
An initial assertion compared expanded and factored SymPy expressions
structurally; changing the assertion to compare their expanded difference
repaired the harness. No mathematical formula or old release changed.

The principal Lean target is the primitive `gcd(s,t)=1` specialization of
(1) and (2), with original physical lattice membership and V134 B convention.
The nonprimitive d reduction, valuation corollaries, index, joint primitivity
and general four-coordinate content criterion remain paper arguments until
separately formalized and reviewed. Root has the decisive candidate and exact
arithmetic proof; no discovery jobs remain live after this certificate.

The rational-circle domain is explicit. The other V134 rational conics,
irrational real circles, general profile-to-semilinear converse, other
exceptional components and a complete weighted shell reindexing remain
separate obligations. Original prime powers, arithmetic weights, exact cuts,
taper and actual height have not been estimated or replaced. The independent
signed bound, uniform actual-height transfer and exact RH implication remain
open.
