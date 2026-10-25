# Fricke, two Fano structures, the hexagon, and E8 resonance

12 September 2026. Following Tom Blackburn's proposal of two triangles in
Fano planes involuting into a hexagon, with E8 interpreted as a resonance.

**Result:** there is an explicit construction connecting a pair of labelled
Fano incidence structures, two isometric E8 lattice realizations, a planar
hexagonal carrier, and the Fricke-odd golden Brandt sector. Its parity
intertwining equations are exact. It does not yet identify their metrics,
multiplication, dynamics, or physical clocks, and it is not an ES reduction.

[Script](sage/fricke_two_fano_hexagon_2026_09_12.sage) and
[receipt](sage/_out/fricke_two_fano_hexagon_2026_09_12.json): 24 exact checks.
These are Sage checks and the mathematical arguments below, not new Lean
certifications. The construction uses the existing Fano receipt 213, E8 code
construction in `first_principles_fano_e8_primes_2026_09_12.sage`, root moments
in receipt 195, and Brandt spectral-triple receipt 36. All were read before
constructing this connection. The latter was rerun successfully this turn.
The norm-square argument uses the same reduction as
`ClassicalRH/Confluence/GramWitness.lean`; no new positivity principle is assumed.

## 1. Two triangles and two incidence structures

Let the Fano points be the nonzero elements of V=F₂³. A line is a triple
{u,v,u+v}. Fix a point P. The three lines through P partition the six
other points into pairs {x,x+P}. Define

\[
\tau(P)=P,\qquad \tau(x)=x+P\quad(x\ne P).
\]

Then τ²=1 and τ swaps all three pairs. It does not preserve the seven
lines of a single labelled Fano plane: an involutory collineation fixes
three points and swaps two pairs, whereas τ fixes one and swaps three.
Receipt 213 already established this restriction.

There is, however, a precise interpretation using **two** incidence structures.
Let L be the original collection of seven lines and let L′=τ(L). Then

\[
L'\ne L,\qquad \tau(L')=L.
\]

Both (V\{0},L) and (V\{0},L′) are Fano planes. They have exactly three
common lines: those through P. Their other four lines are exchanged with
four different triples. These are two labelled realizations of the same
abstract finite geometry, not two distinct isomorphism classes.

Choose independent a,b,P and set c=a+b. The triple
T={a,b,c} is a line of L. Its opposite T′={a+P,b+P,c+P} is a line of L′.
It is not a line of L, since its sum is P rather than zero.

Assign a,b,c to three vectors u₁,u₂,u₃ with sum zero and mutual angles
120 degrees, and assign x+P to the negative of the vector for x. The six
images form a regular hexagon. This is a chosen planar display of the
paired data; it does not make all Fano lines straight Euclidean lines.
The polygon edges of the two triangles form a hexagram, while the six
outer vertices, in cyclic order, form the hexagon.

![Two opposite triangles and their shared centre](sage/_out/fricke_two_fano_hexagon_2026_09_12.png)

For exact coordinates use u₁=(1,0), u₂=(0,1), u₃=(−1,−1) with metric

\[
G_\triangle=\begin{pmatrix}2&-1\\-1&2\end{pmatrix}.
\]

All six vectors have squared norm 2. Among their 15 unordered pairs,
six squared distances are 2, six are 6 and three are 8. Thus regularity
does not depend on numerical plotting.

## 2. The swap lifts to two E8 lattice realizations

Extend τ to the eight coordinates labelled by F₂³ by fixing zero. Its
permutation matrix U₈ is orthogonal and U₈²=I.

The extended Hamming code C consists of evaluations of affine linear
functions on F₂³. It has dimension four, is self-dual, and has weights
0,4,8 with multiplicities 1,14,1. The seven weight-four supports containing
zero are exactly zero adjoined to the seven Fano lines. Define C′=U₈C.

The computation gives

\[
C'\ne C,\quad U_8C'=C,\quad \dim(C\cap C')=3.
\]

Apply the existing Construction A normalization:

\[
\Lambda_C=\{z/\sqrt2:z\in\mathbb Z^8,\ z\bmod2\in C\}.
\]

This is the even unimodular E8 lattice, with the explicit root isometry
checked in the earlier construction and again here. Coordinate permutation
gives another realization ΛC′, and

\[
\boxed{U_8\Lambda_C=\Lambda_{C'},\qquad
       U_8\Lambda_{C'}=\Lambda_C.}
\]

Each has 240 norm-two roots. Their root sets in these coordinates are
different and share 112 roots. Their lattice intersection has index two
in either lattice because the code intersection has dimension three.

Thus the triangle-pair involution can be lifted to an exchange of two
isometric E8 realizations. It is not an automorphism of either fixed
realization. It also does not mean that two physical E8 objects have been
derived, or that octonion multiplication is preserved. Orientations and
multiplication signs require additional structure.

## 3. An actual intertwiner with the Brandt Fricke action

In the Brandt convention used by
[receipt 36](../05_brandt_hamiltonian/sage/36_atkin_lehner_symmetry_of_real_triple.sage),
W=B₁₆₇(167) is the permutation (4 6)(7 8), with zero-based indices. It
commutes with B=B₂(167). Its odd space is precisely

\[
\ker(W+I)=\ker(B^2+B-I),\qquad\dim=2.
\]

The edge lift of W also commutes with the specified finite Dirac operator,
grading and real structure. This is an exact spectral-geometric symmetry
of that constructed triple. Analytic modular-form sign conventions must
be tracked separately: the functional-equation sign and weight-two Fricke
eigenvalue have opposite signs; see the
[LMFDB definition](https://www.lmfdb.org/knowledge/show/cmf.fricke).

Let Vg=[e₄−e₆ | e₇−e₈]. Then

\[
BV_g=V_g\begin{pmatrix}0&-1\\-1&-1\end{pmatrix},\qquad WV_g=-V_g.
\]

Extend the planar assignment in section 1 linearly to Q:R⁷→R², with
QeP=0. It has rank two and Qτ=−Q. The odd equal-weight sum over the
three pairs is killed because u₁+u₂+u₃=0. Set F=VgQ. Then

\[
\boxed{WF=F\tau,\qquad\operatorname{rank}F=2.}
\]

With a zero column for the coordinate labelled zero, define
F₈=(0 | F):R⁸→R¹⁵. The E8-coordinate lift obeys

\[
\boxed{WF_8=F_8U_8,\qquad\operatorname{rank}F_8=2.}
\]

This is an explicit connection between the involutions, rather than an
inference based on similar diagrams. It is a **parity intertwiner**. It is
not unique or canonical: the point, basis and assignment were chosen.
Both sides act as −I on the two-dimensional image, so parity intertwining
alone is weaker than matching their full spectral geometry. We have not
proved preservation of the inner product, action, Dirac operator, or ES map.

In particular this W is different from the sign(B) involution in the
[nonlinear sector theorem](FORMAL_INVOLUTION_TO_KERR_CHAIN_2026-09-12.md).
W negates both golden eigenvectors; sign(B) fixes one and negates the other.
The present construction does not automatically provide that theorem's
interaction protection.

## 4. What “E8 is a resonance” can mean precisely

An E8 geometry can support oscillatory dynamics, but a resonance requires
an operator, an evolution equation and a time normalization. The existing
chapter already separates the golden E8 projection from the arithmetic
resonance products \(T_{2^a3^b5^c}=T_{2^a}T_{3^b}T_{5^c}\).
Receipt 190's geometric and Hecke identities remain valid;
identifying those phases with physical frequencies is a further assumption.

A concrete illustrative E8 oscillator follows directly from the exact root
moment identity. For the 240 roots α with |α|²=2,

\[
\sum_\alpha\alpha\alpha^T=60I_8.
\]

If one chooses the action

\[
L=\frac m2|\dot q|^2-\frac\kappa2\sum_\alpha(\alpha\cdot q)^2,
\quad m,\kappa>0,
\]

its equation is m q̈+60κq=0, with eight equal frequencies
ω=√(60κ/m). This is an E8-root-based oscillator model. E8 does not set
m or κ, and the resulting isotropic harmonic equation does not uniquely
identify E8: other isotropic frames can produce the same quadratic form.
Nonlinear interactions or additional observables are needed to distinguish
the root geometry physically.

There is a further check on identifying Fricke with a half-cycle. For
H=3I−B on the golden sector,

\[
h_\pm=\frac{7\pm\sqrt5}{2},\qquad
\frac{h_+}{h_-}=\frac{27+7\sqrt5}{22}\notin\mathbb Q.
\]

Under an explicitly chosen harmonic equation q̈+Hq=0 (in normalized units),
ω±=√h± and their ratio is also irrational. A common half-period that
negates every state of both modes would require
ω₊T=(2j+1)π and ω₋T=(2k+1)π, making their ratio rational. Thus there is
no such common T for this evolution. The analogous obstruction holds for
exp(−iHt), whose frequencies are h±, and for harmonic dynamics with H².

Fricke is nevertheless an exact involution. A symmetry operation need not
be realized by waiting a fixed amount of time under the existing generator.
A single occupied mode has its own half-period; a different generator could
implement W. Neither construction establishes a physical Kerr clock.

## 5. What the proposal now establishes

There is a consistent mathematical realization of the sequence

\[
\text{two labelled Fano structures}
\longleftrightarrow\text{two isometric E8 realizations}
\xrightarrow{\text{chosen rank-two map}}
\text{Fricke-odd golden carrier},
\]

with the planar pair displayed as opposite triangles forming a hexagon.
The exchange, E8 lift and parity intertwiner are exact constructions.
The resonance interpretation remains a physical model until an action
preserved by these maps and its evolution are supplied. The tested triangle
exchange is planar inversion (determinant +1), distinct from the internal
mirror reflection (determinant −1) that reverses angular momentum in receipt
203. Matching those operations, and obtaining a Kerr metric, requires more
than the identities proved here.

**Chirality retained before projection (2026-09-12).** The planar determinant
does not determine the chirality of the full exchange. The three-pair coordinate
lift has determinant −1, and its Clifford lift exchanges the two spinor chirality
spaces. The rank-two quotient discards one odd direction. The
[chiral mechanism derivation](FRICKE_CHIRAL_MECHANISM_2026-09-12.md) proves these
statements and keeps their physical field/action identification explicit.
