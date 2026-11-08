# The t=0 parity glue and its primitive return law

30 October 2026. **Universal paper argument with exact external symbolic and
chosen-regression certificates; not a Lean promotion.** The V138 boundary
kernel/unit and reviewed paper factorization are the inputs. The V140 root
and separate plane formalizer own intended-object Lean suppliers. This
assignment authors no Lean source, modifies no previous release and selects
no successor.

## Actual operator and the scoped transport obstruction

Write L for the physical original lattice with column matrix S=octBᵀ/12,
and q for diag(1,2,3,6,1,2,3,6), the physical octavian norm. Bars below are
octavian conjugation. The field conjugation c_K is a different operation.
For any rational original-lattice outer

    b=(s,u,0,0,0,w,0,0),  s²=2U>0, U=u²+w²,

and any rational actual kernel multiplier a with a c_K(a)=1, V138 gives

    a=x(ue3+we7)+y(-we2+ue6)+z(-we0+ue4)+k(ue1+we5),
    U(z²+2k²+6x²+3y²)=1,   2kx+yz=0.

Set R=[[y,k/3],[-2x,z/3]]. Its determinant is zero, and the scalar unit
equation excludes R=0. Every rational rank-one factorization R=pqᵀ has
nonzero rational factors. With

    P=p0 e3+p1 e6,   Q=q0 e0+q1 e7,
    y=p0q0, k=3p0q1, x=-p1q0/2, z=3p1q1,

the actual operator is B=M_a c_K A_b⁻¹=(s/2)L_P L_Q and
q(P)q(Q)=4/s². All products here retain the literal nested order.
The boundary input plane is span(P,Q), from the V138 reviewed paper defect
argument, separately being formalized in V140. For every real ell,kap,

    i=ell P+kap Q,
    j=B bar(i)=(s/2)(kap q(Q)P+ell q(P)bar(Q)).            (1)

The plus sign and bar(Q) in (1) are essential. Q is not generally pure.
Direct expansion of the actual table proves (1) and, without a unit premise,

    L_j L_i=q(i)(s/2)L_P L_Q,
    q(j)=(s²q(P)q(Q)/4)q(i).                              (2)

The certificate checks all entries of these polynomial identities, so its
symbolic support is every real input, not values at sampled test vectors.
Exhaustivity uses the stated defect-plane supplier, not just (2).

The full t=0 carrier span(e0,e3,e6,e7) has metric diag(1,6,3,6), determinant
108. The full s=0 carrier span(e2,e3,e4,e6) has metric diag(3,6,1,3),
determinant 54. A rational invertible matrix T giving a norm similarity
TᵀD_sT=rho D_t, with nonzero rational rho, would imply

    54 det(T)²=108 rho⁴,
    (det(T)/rho²)²=2.                                    (3)

No rational square is 2: a reduced integer numerator/denominator would
both have to be even. Thus there is no rational linear norm similarity of
these entire four-dimensional carriers, even before imposing operator or
lattice compatibility. A rational linear map that is a norm similarity has
rational rho automatically, by evaluating a rational basis vector. This
rules out precisely that full-carrier transport. It does not rule out
family-dependent plane maps, nonlinear maps, correspondences of pairs, or
other transports. A failure of one witness is not the argument for (3).

## Exact original-lattice slice

Independent inversion of the actual S gives, for v=a e0+b e3+c e6+d e7,

    S⁻¹v=(2a,0,0,6b,0,-24b,-a-16b+c,-15b+d).             (4)

Consequently v belongs to L exactly when 2a,6b,-a-16b+c,-15b+d are
integers. The certificate includes both constant integer maps between
these four tests and the eight original coefficients. This independently
confirms the root's inverse; no Euclidean-coordinate integrality surrogate
is used.

For any nonzero rational pair, gcd_Q is the positive generator of its
integer span: choose a positive common denominator E, take the ordinary
gcd of the two integer numerators and divide by E. Integer Bezout makes
this independent of E. Normalize the two axes by

    alpha=gcd_Q(3p0,2p0+p1)>0, beta=gcd_Q(q0,q1)>0,
    P0=P/alpha=(A/3)e3+(C-2A/3)e6,
    Q0=Q/beta=B0 e0+D e7,
    A,C,B0,D integers, gcd(A,C)=gcd(B0,D)=1.              (5)

Below the integer B0 is denoted B for compactness; it is not the operator B
above. Both nonzero coordinate pairs in (5) admit this normalization,
including all zero coordinate endpoints. Put

    F=q(P0)=2A²-4AC+3C²,
    G=q(Q0)=B²+6D².                                      (6)

Both are positive integers. For every real X,Y, (4) becomes

    S⁻¹(XP0+YQ0)=
      (2BY,0,0,2AX,0,-8AX,(C-6A)X-BY,-5AX+DY).          (7)

Call the nonredundant entries T0=2BY,T1=2AX,T2=(C-6A)X-BY,
T3=-5AX+DY. Then

    2CX=2T2+T0+6T1,  2DY=2T3+5T1.

If (7) is integral, Bezout for (A,C) and (B,D) forces 2X,2Y integers.
Writing 2X=M,2Y=N0, the two remaining conditions are exactly

    C M ≡ B N0 (mod 2),   A M ≡ D N0 (mod 2).             (8)

If M is odd and N0 even, (8) makes A,C both even, impossible. The reversed
parities would make B,D both even. If both are odd, (8) is equivalent to
A≡D and C≡B modulo 2. Conversely these conditions suffice in (7). Thus

    XP0+YQ0 in L iff (X,Y) in Lambda,
    Lambda=Z²                                  if not glued,
    Lambda=Z² union ((1/2,1/2)+Z²)              if glued,
    glued iff A≡D and C≡B (mod 2).                         (9)

Replacing Q0 by bar(Q0) replaces D by -D, preserving (9). This is the
coupling absent from the s=0 independent grid. Dividing the two axes
separately by primitive content does not remove it.

## The unit balance decides the glue

Define the signed nonzero rational

    r=(s alpha beta/2)F=N/d,
    N in Z excluding 0, d>0, gcd(N,d)=1.

The unit balance gives r²=F/G, hence

    F d²=G N².                                          (10)

F is odd if C is odd. If C is even, A is odd by primitivity, and F≡2
modulo 4. Likewise G is odd if B is odd; if B is even, D is odd and G≡2
modulo 4. Neither primitive norm is divisible by 4. Equation (10) and
coprimality therefore force N and d both odd: an even numerator would
force 4|F, and an even denominator would force 4|G. Odd integer squares
are 1 modulo 8, so (10) also yields F≡G modulo 8.

There are exactly two possible parity types:

* C,B even: A,D are odd, so the glue in (9) is present. Both F,G are
  2 modulo 4.
* C,B odd: for odd C, F is 1 modulo 8 when A is odd and 3 when A is
  even; for odd B, G is 1 modulo 8 when D is even and 7 when D is odd.
  Equality modulo 8 forces A odd and D even, so no glue is present.

Different parity for C,B is excluded already modulo 2. Thus, **on the
actual rational unit locus**, glued is equivalent to F even, also to G
even. There is no unchecked assumption that every primitive pair is
admissible; (10) is essential to this conclusion.

## Exact signed pair-return mesh and the attained minimum

Write i=XP0+YQ0. Equation (1), the definition of r and the unit equation
give

    j=(Y/r)P0+(rX)bar(Q0).                               (11)

Applying (9) to both vectors reduces the complete return condition to
(X,Y) in Lambda and (Y/r,rX) in Lambda. In the unglued case, the usual
reduced-fraction Bezout argument yields X=d m,Y=N n for unique integers
m,n. In the glued case, write M=2X,N0=2Y with M≡N0 modulo 2. Output
membership forces d|M and N|N0. Write M=d a,N0=N b. Because N,d are odd,
the input and output parity conditions are both exactly a≡b modulo 2.
Then a=m+n,b=m-n for unique integers m,n. These arguments are reversible
and apply to real X,Y, so they prove necessary and sufficient conditions.

The complete returned pairs are therefore

    not glued:
      i=d m P0+N n Q0,
      j=d n P0+N m bar(Q0);                              (12)

    glued:
      i=(d/2)(m+n)P0+(N/2)(m-n)Q0,
      j=(d/2)(m-n)P0+(N/2)(m+n)bar(Q0),                  (13)

for unique m,n in Z. The sign of N, the ordered factor pair and the
conjugated output direction are all retained. For a nonzero represented
pair, (m,n) is not (0,0).

Integer Bezout for N²,d² in (10) gives F=hN²,G=hd² with positive integer
h=gcd(F,G). Thus

    C0=Fd²=GN²=lcm(F,G)>0,
    H=C0                 if not glued,
    H=C0/2               if glued.                      (14)

By (6), (12) and (13), for every return

    q(i)=q(j)=H(m²+n²).                                  (15)

In the glued case C0 is 2 modulo 4, so H is an integer and odd. In the
unglued case C0 is odd. Hence H is always a positive odd integer and is
the exact attained minimum: m²+n²≥1 for any nonzero pair, with equality
at precisely (±1,0),(0,±1). All four inputs and their forced outputs are
retained, not identified by a sign quotient. The same norm conclusion
could be packaged as

    H=lcm(F,G)/gcd(2,F).

The pair's joint original-coordinate content is gcd(m,n). Indeed all
original coordinates of both i,j are divisible by a positive integer e
iff the scaled pair (i/e,j/e) is an original-lattice return; uniqueness of
(12) or (13) makes this equivalent to e|m and e|n. This does not assert
individual primitivity of either vector. The return lattice has index
d|N| in the input-plane lattice: in the unglued case the two covolumes
are d|N| and 1; in the glued case they are d|N|/2 and 1/2.

Every returned physical norm is a multiple of H with a sum-of-two-squares
quotient. This is an exact shell restriction; no growth estimate, complete
source count or arithmetic-weight bound is inferred. Physical q is not
field-norm J or the original gate's integer index without a separate bridge.

## Rational scales, pivots, and exact regressions

For any nonzero rational c, replacing P,Q by cP,Q/c preserves R and the
literal operator. It changes alpha,beta to |c|alpha,beta/|c|, respectively,
and P0,Q0 to sign(c)P0,sign(c)Q0. Thus F,G,r,N,d,glue,H are unchanged;
both mesh integers change by sign(c) for a fixed physical input. Every
two nonzero factorizations of a rank-one 2 by 2 rational matrix differ in
this way. The four formulas p=R[:,j],q=R[i,:]ᵀ/R[i,j] for a nonzero pivot
R[i,j] cover all patches; no individual p or q coordinate is presumed
nonzero. The certificate checks all four pivots in the all-nonzero case,
zero-coordinate cases, and both signed rational rescalings -5/7 and 2/3.

The saved t=0 outer b=e0+(e1+e5)/2 has q(b)=2. With multiplier
a=(e1+e5)/2 it has P=e3,Q=e7/3, primitive P0=e3,Q0=e7,
F=G=6,r=1,glued=true. The previously saved pair i=e3,j=-e7 has norm6;
it was not asserted minimal. The new minimum is 3, attained at

    i=(e3+e7)/2,  j=(e3-e7)/2,
    S⁻¹i=(0,0,0,3,0,-12,-8,-7),
    S⁻¹j=(0,0,0,3,0,-12,-8,-8).                          (16)

The certificate verifies the full 8 by 8 actual operator equality and the
field unit for this witness. Three additional algebraically constructed
cases check an unglued minimum1, an all-four-pivots glued case with
F=54,G=294,r=3/7,H=1323, and an outer with negative s and unglued
minimum9. The negative numerator is preserved. These are chosen exact
regressions, not a parameter/shell scan or evidence by extrapolation.

## Evidence and limits

Run `python3 -B discovery/certify.py --check` from this V140 directory and
`python3 -B discovery/check_manifest.py`. The script parses the immutable
V115 actual table directly, verifies byte identity with its original
generation source and imports no old calculation. It checks (4), the
integer maps, all polynomial identities (1)-(2),(6)-(7), the two norm
identities, and the chosen regressions. All inspected immutable source
hashes are included; no cache is created in a frozen directory.

The arithmetic proof of (8)-(15), the rational-square impossibility and
the interpretation as a complete return law remain paper arguments until
intended-object Lean proofs, default-limit builds, transitive named axiom
audits and independent review complete. Source reconciliation checked the
V138 exact t0 factor/plane result and V139's independent-grid mesh. The
parity glue and conditional half-lcm minimum are absent from those sources;
the coordinator separately cleared the bounded duplicate/scope screen.

No process remains live after this assignment. Root owns integration and
the explicit Lean targets in HANDOFF.md. The full-profile converse,
complete original-weight source coverage, uniform H−G transfer, independent
signed every-height bound and exact moving-height gate-to-RH implication
remain separate open obligations. Coordinate t here is not analytic height.
