# Exact return mesh for the conjugated noncircular component

2026-10-30. **Paper argument and bounded exact external certificates.** This
file makes no Lean promotion. The task is V136's saved `NEXT_TARGET.md`, on
V134's represented `c_K` component. The full-profile converse, other components,
complete-shell coverage and the three RH obligations remain separate.

## Objects and exact result

Use the original physical lattice `L=S Z^8`, with columns
`S_k=octB(k)/12`, the actual octavian product, and the original weighted norm
`q=(1,2,3,6,1,2,3,6)`. Field conjugation `c_K` and octavian conjugation `bar`
remain different operations. Let

    b=s e0+u e1+t e4 ∈ L,       s²+t²=2u²,       u≠0,
    a=(P e3+Q e6)/D,           6P²+3Q²=D²,
    P,Q,D∈Z, D>0,              gcd(P,Q)=1.

The first lattice premise is precisely `s,t,u∈Z` on this slice. Every rational
point of the unit conic has the displayed primitive representation; no
orientation or endpoint has been discarded. Set

    d=gcd(s,t)>0, S0=s/d, T0=t/d, U=u/d∈Z\{0},
    δ=gcd(3Q,2P+Q),       g0=gcd(D,U),
    A=D/(δ g0),           m=A/d.

Integer gcds are nonnegative, including when their arguments are signed.
The consequences `d|u`, `S0,T0,U` odd, `3∤U`, `δ∈{1,3}` and `δ g0|D`
are proved below, rather than imposed as extra assumptions.

For arbitrary real plane parameters λ,μ, put

    i=−λs e0−μu(Q/D)e3+λt e4+2μu(P/D)e6,
    j=−μs e0−λu(Q/D)e3−μt e4+2λu(P/D)e6.                 (1)

Then the necessary-and-sufficient **simultaneous original-lattice return** is

    i,j∈L  iff  λ=m k and μ=m l for unique k,l∈Z.          (2)

The corresponding norm spectrum is exactly

    q(i)=q(j)=2u²(λ²+μ²)
             =2(UD/(δ g0))²(k²+l²).                       (3)

The pair is nonzero exactly when `(k,l)≠(0,0)`. Its minimum positive norm is
the coefficient `2(UD/(δ g0))²`, attained at the four signed coordinate axes.
The outer norm remains `q(b)=4u²`; it is neither the return norm nor the
original gate index. These formulas retain every outer content d.

The two conjugate labels `(P,Q,D)` and `(P,−Q,D)` have contents **exactly
{1,3}**. The orientation with `Q≡P (mod 3)` has δ=3. Therefore its mesh is
exactly one third and its minimum positive norm exactly one ninth of the
opposite orientation's. There is no equal-mesh alternative in this balanced
rational component, even for nonprimitive outer factors.

## Actual operator and factor signs

Preserve V134's inverse convention. Write

    N=4u², r=2tu, z=−2su,
    dvec=z e0+r e4,          v=−(Q/D)e3+2(P/D)e6,
    A0=r L_e1+z L_e4 L_e1,
    A_b=A0/N,               B=M_a c_K A_b⁻¹=L_v L_dvec/N.

The preserved identity is `−M_a c_K A0=L_v L_dvec`. This is not the circular
forward convention `M_a A_b`. In (1),

    i=(λ/(2u))dvec+μu v,        j=B bar(i).

The polynomial swap and both norm identities have been checked directly
against the immutable actual tables. The two plane generators are nonzero
and orthogonal; `q(dvec)=N²/2`, `q(v)=2`. The already verified V133 defect
kernel gives the complete represented plane for this specified operator at
V134's reviewed paper scope. Hence every nonzero pair in (2) satisfies
`L_j L_i/q(i)=B` and `L_j L_i A_b/q(i)=M_a c_K`, in that literal order.
No unconditional full-profile-to-semilinear converse is used or supplied.

## Original coefficients and exact mesh proof

For the slice `w=(a,0,0,b,c,0,e,0)`, inversion of the original basis gives

    S⁻¹w=(2a,0,0,6b,c,−24b,−a−16b+e,−15b).              (4)

Thus membership is equivalent to

    2a∈Z, c∈Z, 3b∈Z, e−a−b∈Z.                          (5)

For necessity, 3b is an integer Bezout combination of 6b and −15b, and the
last expression in (5) is the seventh coefficient plus 15b. Conversely,
all eight entries in (4) are integer combinations of (5). The half-integral
scalar possibility is retained at this stage; it is not silently excluded.

Balance implies `d|u`: at every prime p, if `a=v_p(d)` and `b=v_p(u)`, then
`2a≤v_p(2)+2b`, hence `a≤b`, also at p=2 by integrality of valuations.
The normalized equation is `S0²+T0²=2U²` with `gcd(S0,T0)=1`.
Modulo four excludes opposite parities; primitive content excludes both even,
so S0,T0 are odd. Modulo eight then makes U odd. Modulo three shows that if
3 divided U, it would divide both S0 and T0, impossible. In particular

    gcd(2s,t)=d.                                            (6)

Applying (5) to i first gives `2λs,λt∈Z`. Bezout and (6) say exactly
`λd∈Z`, which also makes λs integral. The remaining two conditions are
`3μuQ/D∈Z` and `μu(2P+Q)/D∈Z`. Bezout gives the exact equivalence

    i∈L iff λd∈Z and μuδ/D∈Z,
    j∈L iff μd∈Z and λuδ/D∈Z.                              (7)

These statements also hold for initially real λ,μ. The lattice conditions
themselves force the needed rationality. Combining (7), write λ=K/d and
μ=L/d for integers K,L. The remaining conditions are

    D | K U δ,          D | L U δ.                          (8)

Euclid's lemma gives `D/gcd(D,Uδ)|K,L`. As shown next,
`gcd(D,Uδ)=δ gcd(D,U)=δg0`; this proves both directions and uniqueness in (2).
The exact norm evaluation gives (3), including zero. This is an exhaustive
mesh on the represented plane, not merely a sufficient common dilation.

The input-only mesh from (7) has steps `1/d` and `D/(|u|δ)`. The return
sublattice has finite index `|U|δD/(δg0)²` in that plane lattice. Joint
primitivity of the pair's original integer coefficients is equivalent to
`gcd(k,l)=1`: division of both coefficient vectors by an integer r preserves
the forced pair, and (2) then requires k/r and l/r to be integers. This is
not separate primitivity of each factor.

## Primitive conic and every prime power

For every primitive conic triple, P,Q,D are odd. Indeed modulo four excludes
one numerator odd and the other even; both even violate primitivity. The
equation makes `3|D`. If 3 divided either P or Q, it would divide the other,
again impossible. At any other common prime of D and P, the equation forces
that prime to divide Q, and conversely. Thus

    gcd(D,P)=gcd(D,Q)=1,       3∤PQ.                         (9)

For clarity, (9) includes p=3 because P,Q are units there, although D is not.
A common prime of `3Q` and `2P+Q` can only be 2 or 3: any other prime
would divide both P and Q. Since `2P+Q` is odd, 2 is excluded. Since `3∤Q`,
its 3-adic exponent in 3Q is exactly one. Therefore δ is 1 or 3, with

    δ=3 iff Q≡P (mod 3),      δ=1 iff Q≡−P (mod 3).         (10)

The two units modulo three exhaust these cases. Replacing Q by −Q swaps
them, so the conjugate δ's are exactly {1,3}. Since `3∤U` and `3|D`,
`gcd(D,Uδ)=δg0`, proving the step used above. Simultaneous antipodes of P,Q
retain δ, but remain separate multiplier labels.

For any prime p, write `e=v_p(D)`, `a=v_p(|U|)` and `ε=v_p(δ)`; ε is zero
except possibly at p=3, where it is 0 or 1. Then

    v_p(A)=max(0,e−a−ε),
    v_p(minimum positive norm)=v_p(2)+2 max(a,e−ε).        (11)

These are exact statements at every exponent, with no squarefree truncation.
In particular, `v_2(minimum)=1`, and
`v_3(minimum)=2(v_3(D)−ε)`. For a jointly primitive return pair,
`v_3(q(i))` equals this same value, since 3 cannot divide k²+l² unless it
divides both k,l. For arbitrary nonzero k,l,
`v_3(k²+l²)=2 min(v_3(k),v_3(l))`, allowing infinity for a zero coordinate.
At p=2 a jointly primitive pair has `v_2(q(i))=1` for opposite parities
and 2 when k,l are both odd. Arbitrary pair content supplies its square
factor as usual. All these claims keep the orientation, rather than selecting
one branch or canceling either external history sign.

There is a further local restriction on possible cancellation. If an odd
p divides U, normalized balance gives a nonzero solution of X²=−1 mod p;
thus p≡1 mod4. If p≠3 divides D, the conic gives X²=−2 mod p; by the
elementary quadratic-residue criterion for −2, p≡1 or3 mod8. Consequently
every prime in `g0=gcd(D,U)` is 1 mod8. Denominator primes 3 mod8 other
than 3 can never cancel against U, at any exponent. This supplementary
residue-class statement is a paper corollary using that standard finite-field
criterion; the exact mesh and (11) do not require the criterion.

## Rational labels, degeneracies, and scope

For rational x,y with `6x²+3y²=1`, choose a common positive denominator D.
If an integer c divides P and Q, `c²|D²` forces `c|D` prime by prime. Dividing
by `gcd(P,Q)` therefore gives exactly the primitive triple used here, without
changing x,y. Nonprimitive supplied labels must be normalized first; their
raw denominator is not the arithmetic denominator in (2). Simultaneously
scaling the outer integer triple only changes d: U, normalized outer
coordinates, minimum norms and the orientation ratio remain unchanged;
the parameter mesh scales by the reciprocal outer content.

Neither conic coordinate may be zero rationally: the equations `D²=3Q²`
or `D²=6P²` have an odd 3-adic valuation on the right after removal of
common content. Similarly s=0 or t=0 would force a rational square equal
to 2, impossible by the 2-adic valuation. If u=0, balance forces b=0 and
the normalized outer operator is undefined; this is outside the positive
outer domain. λ=0 and μ=0 separately are fully retained and attain minimum
norms. Both zero give the zero lattice pair and all unnormalized polynomial
identities; the normalized pair operator is not asserted there. No real-only
axis from the wider V134 family is imported into the rational theorem.

The original physical scale 1/12 is present in (4); no homothety of the
source lattice is made. All factor labels, literal order, conic orientations,
original integer coefficients, multiplicities, and both external history
signs remain distinct. Rational denominators are not the analytic height.
No original prime power, arithmetic weight, taper, integer cut, or actual
height is removed or estimated. This is not complete source counting, a
signed estimate, actual H−G transfer, or an RH implication.

## Evidence and duplication check

The focused check read V136's exact next target; V134's component paper,
table parser, certificate and independent review; V133 `Defect.lean`, the
`continuationDefect` definition in `DefectEnergy.lean`, and
`factorization_iff_plane` in `DefectKernel.lean`; the actual V115
`ClockAlgebra.lean` multiplication/conjugations and integer cast bridges;
and V135/V136's later return sources. The later-source search found the circular content law and
the saved noncircular target, with no earlier noncircular mesh theorem.
The original table source and V134 identities are reused, not called new.

`certify.py --check` replays the original basis inversion, symbolic factor,
swap and norm identities, and eight fixed cases with both orientations.
It includes 3,9,27 denominator powers; partial/full cancellation at 17²;
a noncancelling denominator prime 11; signed outer data; nonprimitive outer
and conic labels; zero and nonzero plane coordinates; original integer
coefficients; exact normalized operators; and one sub-mesh rejection per
orientation. It is not a parameter or shell scan and does not prove the
universal arithmetic statements by samples. `CERTIFICATE.json` stores the
fixed inputs, exact outputs and input hashes. `MANIFEST.json` freezes this
paper, script, certificate and replay log. Independent review and any Lean
promotion remain the next action; no discovery job remains running.

For the simplest outer `b=e0+e1+e4`, the label `(P,Q,D)=(1,1,3)` attains
minimum norm 2 with `i=−e0+e4`, `j=−e3/3+2e6/3`; the conjugate `(1,−1,3)`
has minimum 18. The preserved V134 norm-eight witness is a larger integral
pair on the first plane and is not contradicted. Selected higher denominator
cases give minima 18/162 at D=9 and 162/1458 at D=27. These checks explain
the exact prime-three orientation effect; the exhaustive assertion comes
from the paper mesh proof, not from a finite minimum search.
