# V206: one-sign partner law and primitive coprime obstruction

Evidence: **paper argument with reproducible exact external coefficient
certificates, not a Lean theorem**. No shell scan or new formalization.
`partner_constraints.py` reads the literal original `star` and `octB` sources;
`CERTIFICATE.json` retains their hashes, exact reduced systems, lattice maps and
the V204 specialization. The coordinator's focused duplicate check found no
existing general two-lift result at this scope. V114 already supplies the
paper four-line/orthogonality result and identity planes; those are not new.

## Selected statement

Let x,y be nonzero members of the original physical lattice
`octB^T * Z^8 / 12`. Let x be primitive in that full integer coefficient
lattice. Write n=q(x), m=q(y), assume m is a positive integer and gcd(n,m)=1.
Assume, for every real v, the specified linked transport

    n cm2(y ⋆ v) = -m cm2(x ⋆ v),
    n cm3(y ⋆ v) =  m cm3(x ⋆ v),
    n cm6(y ⋆ v) = -m cm6(x ⋆ v).

If n=p^e for an odd prime p, e>=1, and n>=5, then x occupies one of the four
known identity planes `(0,7)`, `(3,6)`, `(1,5)`, `(2,4)`. Equivalently, such a
transport is impossible for a nonidentity-profile primitive x. No primitivity
of y is needed; m need not itself be a prime power.

The stronger B-cut assertion below covers every prime p and n=p^e>=2.
The selected joint A/B statement does **not** cover primitive A-cut norms 2,3
or higher powers of 2, other linked signs, arbitrary full-profile collisions,
or imprimitive inherited unit-line couplings. It supplies no weighted signed
estimate or RH implication.

## Exact equations, including both cut alternatives

V205 already proves that x and y separately occupy A={0,3,6,7} or
B={1,2,4,5}. Put r=m/n>0. Normalize the y quadratic coordinates by r:
`Y_ij=y_i*y_j/r`, and put `X_ij=x_i*x_j`.
The script compares q together with every upper-triangular entry of all three
CM pullbacks. The four exact systems have ranks AA=6, AB=12, BA=12, BB=6.
The AB and BA systems force both weighted plane norms of x and y to zero;
positive definiteness excludes every nonzero cross-cut pair. Thus both lifts
occupy the same cut. This exclusion is for the *specified sign*, not a claim
that identity profiles lack cross-cut representatives under other signs.

For either common cut write

    A: x=(a,0,0,b,0,0,c,d), U=a²+6d², V=6b²+3c²;
    B: x=(0,a,b,0,c,d,0,0), U=2(a²+d²), V=3b²+c².

Let u=(a,d), v=(b,c), with their indicated weighted norms U,V; use primes
for the corresponding y coordinates and norms. The same-cut reduced system
is exactly

    U' = r V,        V' = r U,
    u'_i v'_j = -r u_i v_j       (i,j=1,2).

All eight input coordinates were retained in deriving these identities.
They are sufficient as well as necessary for the specified three CM
identities together with norm scaling. In particular, after any fixed linear
change separately in the two planes, the cross identities remain

    n u'_i v'_j = -m u_i v_j.                         (1)

### Full rank-one solution and degeneracies

If U,V>0, the nonzero rank-one matrix identity gives u'=lambda*u and
v'=mu*v, where lambda*mu=-r. The norm equation gives
lambda² U=rV, hence lambda/mu=-V/U. Therefore all partners, and only those
partners, have the form

    u'=t V u,       v'=-t U v,       r=t² U V,         (2)

with t nonzero. Rational x,y give rational t by any nonzero u coordinate.
Conversely substitution in the complete coefficient system proves (2) for
every such t, with q(y)=t²UV(U+V).

If U=0 and V>0, y lies in the U-plane and may be any nonzero vector there;
the ratio is determined by q(y)/q(x). If V=0 and U>0, y lies in the V-plane
and is otherwise arbitrary nonzero. U=V=0 is excluded. The four individual
planes are exactly the already known identity-preserving planes, so a
nonidentity profile has U,V>0. No claim of novelty is made for those planes.

For V204, a=-3*t0, b=0, c=s0, d=t0, so U=15*t0² and V=3*s0².
Taking t=1/(3*s0*t0) in (2) gives
`y=(-3*s0,0,0,0,0,0,-5*t0,s0)` and r=5 when s0*t0 is nonzero.
Its parameter-zero cases lie in the stated degeneracies. Thus (2) contains,
and does not rename, the old ratio-five family.

## Exact physical lattice coordinates, both directions

The raw coefficient vectors are obtained by multiplying the physical vector
by `12*(octB^T)^(-1)`:

    A: (2a,0,0,6b,0,-24b,-a-16b+c,-15b+d),
    B: (0,4a,6b,-6a+24b,-3b+c,
        26a-96b+2d,16a-60b,15a-56b+d).

These are identities in the original basis, not a replacement lattice.

### A cut

Every lattice point, and only a lattice point, is uniquely parametrized by
integers A,R,C,E as

    a=A/2, b=R/6, c=A/2+8R/3+C, d=5R/2+E.

Its original coefficients are

    (A,0,0,R,0,-4R,C,E).                              (3)

Indeed the first, fourth, seventh and eighth coefficients recover A,R,C,E;
substitution proves the reverse direction. Primitivity is therefore exactly
gcd(A,R,C,E)=1.

Use doubled plane coordinates

    X_U=(A,D)=(2a,2d),   X_V=(R,S)=(6b,2(c-b)),
    D=5R+2E,            S=A+5R+2C.

Equivalently these are arbitrary integers satisfying

    D = R (mod 2),      S = A+R (mod 2).              (4)

The reverse recovery is E=(D-5R)/2, C=(S-A-5R)/2. The norms are

    U=(A²+6D²)/4,
    V=(R²+2RS+3S²)/4=((R+S)²+2S²)/4.               (5)

For every odd prime p, including 3, p divides all A,D,R,S if and only if
it divides all A,R,C,E: the reverse direction uses that 2 is invertible
modulo p. The same equivalence holds for every odd modulus, including p^e.
Hence primitive x has at least one p-unit among A,D,R,S. This is the only
place oddness is needed in the A argument; it must not be silently extended
to p=2.

### B cut

The exact independent integer plane coordinates are

    (r0,s0,h,k)=(a+d,a-d,2b,c-b).

Their inverse is a=(r0+s0)/2, d=(r0-s0)/2, b=h/2, c=h/2+k.
The original coefficients are

    (0,2r0+2s0,3h,-3r0-3s0+12h,-h+k,
       14r0+12s0-48h,8r0+8s0-30h,8r0+7s0-28h).     (6)

Substitution proves integer plane coordinates suffice. The certificate gives
an explicit integer left inverse of the 8-by-4 map in (6), checked by matrix
multiplication, proving necessity as well. Consequently coefficient
primitivity is exactly gcd(r0,s0,h,k)=1, for every prime including 2 and 3.
The plane norms are the positive integral forms

    U=r0²+s0²,       V=h²+hk+k².                     (7)

Thus this cut is an actual direct sum of its two plane lattices; no omitted
denominator or hidden finite-index saturation is assumed.

## Primitive prime-power obstruction

Suppose U,V>0. Apply (1) in the integer plane coordinates just given, using
doubled coordinates for A and the exact coordinates for B. Coordinates for
y are integers as well. Since gcd(n,m)=1, equation (1) implies

    n divides every X_U_i X_V_j.                    (8)

For n=p^e, choose a coordinate of x not divisible by p, which exists by
primitivity and the preceding exact equivalences. This coordinate is coprime
to n. If it belongs to X_U, (8) forces n to divide both X_V coordinates;
if it belongs to X_V, it forces n to divide both X_U coordinates.

In A, the opposite block is nonzero, and (5) is a positive definite integral
quadratic form divided by 4. Its norm is therefore at least n²/4. For n>=5,
this exceeds n, contradicting U+V=n. The argument is valid for all odd prime
powers n>=5, not only prime shells. In B, (7) is positive integral, so the
opposite block norm is at least n², already contradicting U+V=n for n>=2.
The conclusion is that one block must vanish, yielding the known identity
planes as asserted in the selected statement.

This argument requires primitivity of x, and does not prove that all
Mangoldt-supported shell pairs have only identity collisions. Scaling a
primitive unit-line representative can enter prime-square shells, and such
inherited couplings remain available. Nor does the selected result address
the other two nontrivial linked signs or the all-positive branch.

## First useful Lean obligation and exact next action

Root's selected uniform diagonal coordinates simplify the positivity supplier:

    A: Z=(2a,2d,2c+4b,2c-2b)=(A,D,R+S,S),
       4q(x)=Z0²+6Z1²+Z2²+2Z3²;
    B: Z=(2a+2d,2a-2d,3b+c,c-b)=(2r0,2s0,2h+k,k),
       4q(x)=Z0²+Z1²+Z2²+3Z3².

All four coordinates are integers for every physical lattice vector in the
respective cut. The first two and last two still lie in the separate planes,
so their cross-products satisfy (1). At an odd prime p, divisibility of all
four Z coordinates is equivalent to coefficient divisibility: A recovers
R=Z2-Z3 and uses (3)-(4); B recovers r0=Z0/2, s0=Z1/2,
h=(Z2-Z3)/2, k=Z3 and uses (6). Thus primitivity supplies a p-unit coordinate.
Equation (8) makes every coordinate in the opposite block divisible by n.
If that block is nonzero, one integer coordinate has absolute value at least
n. Its square is at most 4n by the displayed positive weighted norm identity.
This gives n²<=4n, impossible for n>=5. This proves the same selected joint
odd-prime-power endpoint without a separate positive binary form theorem.
The script also checks these two diagonal norm identities exactly.

Root may select the stated one-sign primitive coprime obstruction. Its
necessary suppliers are: same-cut exclusion and six quadratic equations
over the original star; both-direction lattice coordinates; one-sided
primitivity and odd-modulus content equivalence; elementary prime-power
divisibility and positive integral quadratic lower bounds; and the existing
identity-plane supplier if phrasing the endpoint as a profile statement.
The sharper support-plane endpoint can avoid requiring a new identity
classification. Kernel checks, axiom audit and fresh independent review are
still required before any promotion. No job is running and no successor is
started by this worker.

Reproduction from the repository root:

    PYTHONDONTWRITEBYTECODE=1 python3 research/candidates/v206-profile-realization/partners/partner_constraints.py

All original weights, full shells, physical k/12, actual star and original
height remain unchanged; the paper result does not assert a bound on them.
