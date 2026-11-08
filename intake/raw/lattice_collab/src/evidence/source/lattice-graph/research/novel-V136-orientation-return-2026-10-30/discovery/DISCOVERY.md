# Conjugate content conservation and prime-power orientation saturation

2026-10-30. **Paper argument; selected exact external checks.** No claim below
is promoted to Lean by this document. Root separately owns the actual
four-coordinate original-lattice return bridge. This is a bounded addition to
V135, not a complete collision classification or an RH estimate.

## Exact objects and the new statement

Retain V135's physical lattice at scale 1/12, its literal operator
`B=M_a A_b`, its parameter swap, and both external history signs. For the
actual balanced quaternion outer factor write

    b=(s,A/2,0,0,t,C/2,0,0),
    s,t,A,C in Z, A=C (mod 2), A²+C²=2(s²+t²).

Set B=(A+C)/2 in Z; this B is an integer coordinate, not the operator B above.
Use every primitive signed circle label P²+Q²=D², gcd(P,Q)=1, D>0. For the
two conjugate labels (P,+Q,D) and (P,−Q,D), define

    K± = (P±Q)A ∓ 2QB = AP ∓ CQ,
    H± = ±QA + (P∓Q)B,
    c± = gcd(K±,H±),          g = gcd(A,B),
    N0 = A²−2AB+2B² = (A²+C²)/2 = s²+t²,
    G± = gcd(Ds,Dt,K±,H±).

All gcds are nonnegative integer gcds. The **new global conservation law** is

    gcd(c+,c−) = g,
    c+ c− = gcd(N0,D²g²).                                  (1)

This law holds for every integer A,B, even without balance or s,t. It keeps
the two labelled orientations separate. It says where their combined content
can come from, not merely how to recalculate either individual gcd.

For nonzero balanced b, N0>0, g>0 and G±>0. At a prime p dividing D, let

    e=v_p(D)>0, a=v_p(g)=min(v_p(A),v_p(C)),
    n=v_p(N0), d=min(v_p(s),v_p(t)),
    z±=v_p(c±), q±=v_p(G±),

with v_p(0)=infinity only for individual zero coordinates. All displayed
minima a,d and n are finite in this nonzero balanced case. Then

    min(z+,z−) = a,
    max(z+,z−) = a+min(n−2a,2e),
    q± = min(e+d,z±).                                       (2)

Thus exactly one orientation can gain content at each denominator prime;
its gain is the norm's excess over primitive coordinate content, capped at
**twice** the denominator exponent. The original s,t constraints then impose
the separate cap e+d. The winning sign may differ at different primes.

There is also an exact branch-selection rule, at every exponent. Normalize
A0=A/p^a, C0=C/p^a. For 1<=r<=2e,

    z± >= a+r  iff  C0 = ±P Q^(-1) A0 (mod p^r).             (3)

Here Q is a unit modulo p^r and (P Q^(-1))²=−1 modulo p^(2e).
These are two distinct isotropic lines modulo p. No division by A0, C0,
s or t is used. Equivalently, writing B0=B/p^a, use the single congruence
`±Q A0+(P∓Q)B0=0 mod p^r`. For r>2e neither orientation has z±>=a+r.
For 1<=r<=min(n−2a,2e), exactly one sign meets (3), with the same sign at
every such r. If n−2a<r<=2e neither does. This includes the zero excess case.

## Proof of the global law

Primitive circle parity gives D odd, P,Q of opposite parity and
gcd(D,P)=gcd(D,Q)=1. To see the latter statements, a prime dividing D and
one numerator divides the other by the circle equation, contradicting
gcd(P,Q)=1. In particular gcd(D²,2P)=gcd(D²,Q²)=1. This covers the four axis
endpoints: there D=1, and no denominator prime occurs.

For either sign the integer matrix T± sending (A,B) to (K±,H±) satisfies

    det T± = D²,                    T+ + T− = 2P I,
    (P−Q)K+ + 2QH+ = D² A,
    −QK+ + (P+Q)H+ = D² B,                                  (4)

and the analogous identities with Q replaced by −Q. Also

    H+ H− = D² B² − Q² N0.                                  (5)

First suppose g=1. By (4), c± divides D²A and D²B; an integer Bezout
combination gives c±|D². Conversely, any divisor of D² and H± also divides
K±, using the second identity in (4) and the coprimality with Q. Hence

    c± = gcd(D²,H±).                                        (6)

A common divisor of c+ and c− divides D² and, by the matrix sum in (4),
both 2PA and 2PB. Bezout for A,B makes it divide 2P, so it is 1. Thus the
two gcds on the right of (6) are coprime. For any prime, at most one of
these gcds has positive exponent; comparing that exponent proves

    gcd(D²,H+) gcd(D²,H−) = gcd(D²,H+H−).

Now (5) and gcd(D²,Q²)=1 give c+c−=gcd(D²,N0), proving (1) when g=1.
For g>0 divide A,B by g. Both c± scale by g and N0 scales by g², giving
(1) for arbitrary nonzero (A,B). If g=0, A=B=0, all four K,H and N0 vanish;
both identities in (1) are exactly 0=0. No division by g is used in that case.

## Proof of every-prime-power selection and saturation

Fix p|D. It is odd and P,Q,P+Q,P−Q are p-adic units: if P±Q vanished
modulo p, the circle equation would give 2Q²=0 modulo p, a contradiction.
Because p is odd, the change (A,B)<->(A,C) with C=2B−A preserves local
content. Divide the coordinates by p^a, so at least one is a p-adic unit.

The adjugate equations (4) show that the normalized output content cannot
exceed 2e: a greater common power would divide both normalized inputs.
For 1<=r<=2e, (4) and Q's invertibility show that p^r divides both normalized
K,H exactly when p^r divides normalized H. The first formula for H or the
unit P+Q makes this equivalent to p^r dividing normalized K, hence to (3).
This proves the exact individual formula, with v_p(0)=infinity allowed,

    z± = a+min(2e, v_p(K±/p^a))
       = a+min(2e, v_p(H±/p^a)).                            (7)

It also shows the saturation cannot be escaped by a zero H or K.
The first identity in (1) gives min(z+,z−)=a. The second gives
z++z−=min(n,2a+2e), hence the max formula in (2). Equations (2),(3) now
give the exact threshold allocation. The G exponent follows directly from
the still-retained Ds,Dt factors. This final cap is not discarded merely
because the two-circle numerator law is exact.

## Prime 2, other primes, endpoints, and zero coordinates

For every p not dividing D, T± is invertible modulo each p^r by its
adjugate. Thus v_p(c±)=v_p(g), and

    v_p(G±)=v_p(gcd(s,t,A,B)).                              (8)

This includes p=2 and keeps the original half-integral lattice condition.
At 2 one must use g=gcd(A,B), **not** gcd(A,C). For example A=2,C=0,B=1
has gcd(A,B)=1 despite gcd(A,C)=2. The original integer coordinates permit
both odd A,C and even A,C; neither parity class has been removed. Since D
is odd, prime 2 is never a denominator prime in (2),(3).

Individual zero A,C,s,t are allowed. If A=0 or C=0 and (A,C) is nonzero,
then n=2a at any odd denominator prime and there is no orientation gain.
If s=0 or t=0, d is the valuation of the nonzero coordinate; the cap in
(2) still applies. Zero H or K is governed by (7). At a circle endpoint
D=1, both contents equal g and (8) covers every prime. For all-zero b,
all G values are zero; both represented factors vanish for every parameter.
No positive mesh or minimum is assigned to this case.

## Consequences on the actual represented pair

Use the independently reviewed V135 paper G criterion, pending root's new
Lean bridge: the simultaneous parameter mesh is D/G± and the positive norm
spectrum is `N0*(D/G±)²*(k²+l²)`. For nonzero balanced b the exact minimum
is `N0*(D/G±)²`, attained when k²+l²=1. These are paper consequences until
the intended-object bridge and subsequent arithmetic are formalized/reviewed.

From (1),

    gcd(G+,G−)=gcd(Ds,Dt,g).                               (9)

Away from D the two exponents agree; at p|D their difference has magnitude
at most 2e, even after the Ds,Dt cap. Therefore the numerator and denominator
of the reduced mesh ratio G−/G+ each divide D². The numerator and denominator
of the reduced ratio of positive minima each divide D⁴. This is an exact
orientation sensitivity bound, not a shell-count estimate.

The selected composite-denominator check (s,t,A,C)=(0,65,23,89),
(P,Q,D)=(16,63,65), has c+=G+=169 and c−=G−=25. Prime 13 chooses the plus
orientation and prime 5 the minus orientation. Its two minimum norms are
625 and 28561. This demonstrates why one must retain the full prime-local
orientation label rather than globally prefer one conjugate circle.

## Evidence, duplicate check, and scope

The bounded source search inspected V125–V135 Lean, Python and paper files
for conjugate content, orientation, prime-power and saturation statements.
V135 already supplies the determinant-D² away-from-D law and witnesses; those
are prerequisites, not new claims here. No matching conjugate conservation
or exact saturated allocation law was found in this inspected range. The
exact source dependencies and hashes are recorded by `certify.py`.

`python3 .../discovery/certify.py --check` replays a fixed list of selected
integer/rational checks against `CERTIFICATE.json`. It checks identities,
global conservation, prime-power thresholds, the separate G cap, original
integer coefficient reconstruction, half-integral parity, endpoints and the
zero vector. There is no shell enumeration, parameter search, numerical
average or tolerance. The finite replay does not prove universal claims or
minimality; the paper arguments above provide those candidate conclusions.

Full Lean formalization and independent nonauthor review remain required.
Other conic components, the full-profile converse, signed source calibration,
complete weighted sums and every RH obligation are unchanged. Circle
conjugation is a label change, not cancellation of the external positive and
negative histories. Literal order, coefficients, norms, multiplicities,
original prime powers/weights, exact cuts and actual height are retained.
