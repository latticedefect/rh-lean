# Exact content and least-common-multiple return law on the full s=0 boundary

30 October 2026. **Universal paper argument and exact external certificate.**
This artifact does not promote any assertion to Lean. The independent V138
review supplies the boundary factorization and plane at paper scope; root
and a separate formalizer own the new intended-object Lean suppliers. No
profile converse, other boundary component, weighted coverage or RH estimate
is asserted here.

## Statement over the actual objects

Let L be the physical lattice with original integer columns `octB/12` and
let `q=diag(1,2,3,6,1,2,3,6)` be the physical norm form. Retain the literal
octavian product, octavian conjugation bar, and field conjugation c_K.
Take rational

    b=(0,u,0,0,t,w,0,0) in L,  t²=2(u²+w²)>0.

Original membership means `t,2u,u+w` are integers. In particular u,w may
both be half-integral. For a full s=0 kernel field-unit multiplier write

    a=x(ue3+we7)+y(-we2+ue6)+z(ue0+we4)+k(-we1+ue5),
    (u²+w²)(z²+2k²+6x²+3y²)=1,  ky+xz=0.

V138 factors the nonzero rank-one matrix

    R=[[z/3,2k/3],[y,-2x]]=p qᵀ,
    P=p0 e2+p1 e4,  Q=q0 e3+q1 e6,
    B=M_a c_K A_b⁻¹=(t/2)L_P L_Q,  q(P)q(Q)=4/t².

Both P,Q are nonzero rational vectors. V138's reviewed paper plane theorem
gives all represented inputs `i=lP+kQ` and the forced output

    j=(t/2)P⋆(Q⋆bar(i))
     =(t/2)(k q(Q)P-l q(P)Q).                              (1)

The second equality is independently checked symbolically from the actual
table in this certificate. The letter k in (1) is the input coefficient;
the kernel's k label above remains a separate multiplier label.

For a nonzero rational pair define `gcd_Q(a,b)>0` as the positive generator
of `Za+Zb`. More concretely choose any positive common denominator E and set
`gcd_Q(a,b)=gcd(Ea,Eb)/E`. Integer Bezout proves this is independent of E.
Set

    alpha=gcd_Q(2p0,p0+p1),
    beta =gcd_Q(3q0,2q0+q1),
    P0=P/alpha,  Q0=Q/beta,
    F=q(P0),  G=q(Q0),
    r=(t/2)q(P)beta/alpha=(t alpha beta/2)F=N/D,
    N in Z\{0},  D in Z_{>0},  gcd(N,D)=1.                 (2)

The content pairs cannot both vanish unless P=0 or Q=0 respectively, so
alpha,beta are positive and every division in (2) is justified. For all
real l,k, not merely rational trial coefficients, the exact return law is

    i,j in L  iff  l=(D/alpha)m, k=(|N|/beta)n
                    for unique m,n in Z.                  (3)

The primitive direction norms F,G are positive integers. They obey

    F=h N²,  G=h D²,  h=gcd(F,G)>0,
    C=F D²=G N²=lcm(F,G).                                 (4)

Every returned pair is therefore exactly

    i=D m P0+|N| n Q0,
    j=sign(N)(D n P0-|N| m Q0),
    q(i)=q(j)=C(m²+n²).                                   (5)

The attained positive minimum is C, with the four inputs `(m,n)=(±1,0),
`(0,±1)` and their forced outputs. Thus (3) is a necessary-and-sufficient
mesh, not merely a sufficient common dilation. Its index in `L intersect
span(P,Q)` is `D|N|`. Joint primitivity of the ordered pair in the original
integer lattice is exactly `gcd(m,n)=1`.

## Original-lattice slice and content proof

For `v=X e2+Y e3+Z e4+W e6`, independent inversion of the original matrix
gives

    S⁻¹v=(0,0,6X,24X+6Y,Z-3X,-96X-24Y,
                 W-60X-16Y,-56X-15Y).                     (6)

All these coordinates are integral exactly when

    2X, 3Y, X+Z, 2Y+W are integers.                       (7)

Here is an explicit integral equivalence, rather than a numerical rank or
Hermite-form observation. Calling entries 2,3,4,6,7 of (6) c2,c3,c4,c6,c7,

    2X=-c2+5c3+2c7,       3Y=-4c2+8c3+3c7,
    X+Z=c4+2(2X),         2Y+W=c6+30(2X)+6(3Y).

Conversely, from A=2X,B=3Y,C0=X+Z,D0=2Y+W the eight entries in (6) are

    (0,0,3A,12A+2B,C0-2A,-48A-8B,D0-30A-6B,-28A-5B).

Both constant integer maps are stored and checked in `CERTIFICATE.json`.
Crucially (7) splits on the two disjoint supports of P and Q. Integer Bezout
for the normalized content pairs proves, for every real l,k,

    lP+kQ in L iff alpha*l in Z and beta*k in Z.           (8)

This also proves universal rational normalization, including axis endpoints:
writing

    a=2p0/alpha, c=(p0+p1)/alpha,
    b=3q0/beta,  d=(2q0+q1)/beta,

gives integer pairs with `gcd(a,c)=gcd(b,d)=1` and

    P0=(a/2)e2+(c-a/2)e4,     F=a²-ac+c²,
    Q0=(b/3)e3+(d-2b/3)e6,   G=2b²-4bd+3d².              (9)

These are identities in the original physical metric, not coordinatewise
Euclidean norms. The primitive integer pairs are nonzero, so F,G>0.
All rational labels admit the normalization by common denominators; no
nonzero-coordinate pivot is assumed in this step.

Let `v=alpha*l`, `w0=beta*k`. By (1), (8) applied to both vectors gives

    v,w0 in Z,   r*v in Z,   s*w0 in Z,
    s=(t/2)q(Q)alpha/beta,   r*s=1.                       (10)

For the reduced signed r=N/D, integer Bezout implies `r*v in Z` iff D
divides v, and `s*w0 in Z` iff |N| divides w0. This proves both directions
and uniqueness in (3). It preserves the sign of r rather than silently
replacing the operator by its antipode.

The unit equation gives `r²=F/G`, whence `F D²=G N²`. Coprimality gives
`N²|F` and `D²|G`: a Bezout identity for N²,D² removes the opposite square.
The common positive quotient h satisfies `F=hN²,G=hD²`. Since
`gcd(N²,D²)=1`, their gcd is h and their lcm is `hN²D²`, proving (4).
Orthogonality of P0,Q0 then proves the norm and output statements (5).
The minimum follows because a nonzero integer pair has `m²+n²>=1`, with
equality precisely on the four axes stated above.

The input-only lattice in (8) has basis P0,Q0. Formula (3) replaces it with
D P0,|N| Q0, giving the index. If all original integer coordinates of i
and j have common divisor e>1, the scaled ordered pair `(i/e,j/e)` is a
returned pair. Applying (3) forces e to divide m,n. The converse follows
by linearity. This proves the joint-primitivity statement; it does not
assert individual primitivity of either factor.

## Invariance, all pivots, and shell scope

For any nonzero rational cScale, relabeling
`P'=cScale P,Q'=Q/cScale` preserves R and the literal operator. Content
scales by the absolute rational factor:

    alpha'=|cScale|alpha, beta'=beta/|cScale|,
    P0'=sign(cScale)P0, Q0'=sign(cScale)Q0.

Consequently F,G,r,N,D,h,C and the physical return lattice are unchanged.
For a fixed physical i, its mesh integers are both multiplied by
`sign(cScale)`. No signs, labels or multiplicities are discarded.

Any two nonzero rank-one factorizations R=pqᵀ=p'q'ᵀ differ by such a
nonzero rational cScale: choose any nonzero entry, compare that nonzero
column to obtain p'=cScale p, then compare its nonzero row coefficient to
obtain q'=q/cScale. V138's formula `p=R[:,j],q=R[i,:]/R[i,j]` covers all
four possible nonzero pivots. Thus the new content law is pivot independent.
It divides by neither p0 nor p1 nor q0 nor q1; zero labels remain included.

For this fixed boundary operator the exact physical shell restriction is
`n=C(m²+n0²)` with integer m,n0, not an asymptotic shell count. In particular
C divides every returned norm and a shell below C has no represented pair.
No odd-shell exclusion follows. One optional paper corollary is C odd:
primitive `(a,c)` makes F odd modulo 2, the square relation r²=F/G makes
the 2-adic exponent of G even, and primitive `(b,d)` makes G either odd
or exactly twice an odd integer by (9). Thus G, N,D and C are all odd.
This observation is separate from the core mesh theorem and is not claimed
as a Lean endpoint here.

The outer has norm `q(b)=2t²`, with integer nonzero t, and remains a
different shell index. The saved exact outer
`b=(0,1/2,0,0,1,1/2,0,0)` and multiplier `(-e1+e5)/2` have
`P=e2,Q=(2/3)e6`, alpha=1,beta=2/3,F=G=C=3,N=D=1.
Equation (5) includes exactly the saved pair `i=e2,j=-e6` with norm3.
It prevents carrying the old primitive w=0 odd-shell exclusion into this
component. No assertion about source(2,3) calibration follows.

## Reproducible evidence and handoff

Run `python3 discovery/certify.py --check` from the V139 directory, then
`python3 discovery/check_manifest.py`. The script parses the preserved V115
actual source independently and checks it is byte-identical to the original
generation source. It imports no earlier experiment and creates no cache in
a frozen release. It checks the two integral slice maps, the universal
literal forced-output identity with sign/order, norm forms, and relabeling
identities symbolically. Four algebraically selected cases additionally
check exact field units, actual normalized operators, original coefficient
vectors, two mesh generators, rejection of both half steps, and signed
rational relabelings. The all-nonzero case checks all four rank-one pivots.
The other cases retain zero labels and reduced numerators/denominators 7
and 3. These finite checks are external evidence, not the universal proof.

The local duplicate screen read V135's exact gcd/denominator mesh, V136's
orientation-content theorem, V137's different slice, and V138's exact
boundary target, discovery and independent review. Their existing laws
do not contain this enlarged s0 primitive-direction lcm law. The sole
coordinator independently cleared duplication/scope before this task.
The universal arithmetic argument above is new paper scope; completed
Lean status requires the separately owned sources, default-limit builds,
named transitive axiom audits, and independent nonauthor review.

No process remains live. Root owns integration and the arithmetic Lean
handoff. The immediate bounded target is to formalize (3)-(5), using the
root's exact lattice slice and the separate full boundary-plane supplier,
with universal rational content normalization explicitly discharged. This
task does not select a wider successor. The t=0 boundary, full-profile
converse, weighted coverage, uniform transfer, signed same-height bound,
and exact moving-height RH implication remain separate open obligations.
