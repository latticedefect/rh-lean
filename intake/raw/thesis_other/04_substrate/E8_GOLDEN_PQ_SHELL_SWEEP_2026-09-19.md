# The golden shell across the finite P,Q wave

19 September 2026. Tom Blackburn's question and the golden-prime shell
construction are his. This note adds an assistant-supported finite sweep
and an exact comparison with the icosian fivefold mirror. It is a check of
the specified arithmetic carrier, not independent physical validation or
an RH proof.

## Result and scope

The outer levels are the eleven **strict golden-factor primes** \(P<1000\)
in Chapter 4's current census:

\[
23,67,107,167,191,199,251,383,461,499,677.
\]

At each level, the inner variable runs over **every prime**
\(2\le q\le P\), as in the current
[Lean `primeWaveSupport`](../16_riemann_hypothesis/lean_rh_final/RHClose/InvoluteQToP.lean).
The calculation also includes every prime-power tooth \(q^e\le P\)
and uses index 1 solely as the identity control. The finite bound
\(P<1000\) is the published thesis census used here; it is not a claim
about all primes without a bound.

The [Sage sweep](sage/216_golden_PQ_shell_sweep.sage) verifies **2,950 exact
assertions** and records every coefficient, its polynomial, real embeddings,
and prime-phase angles in the [JSON receipt](sage/_out/216_golden_PQ_shell_sweep.json).
There are **621 prime teeth** and **779 teeth including prime powers** across
these eleven levels. The matrix controls at each level are \(q=1,2,3,5,7,P\).
The [companion E8 norm-shell calculation](sage/217_e8_norm_shell_PQ_bridge.sage)
adds 555 exact checks at \(q=1,2,3,5,7\).

**Ten levels have one two-dimensional golden shell at every tooth.**
At \(P=251\), the \(q=2\) golden factor occurs twice. The \(q=3\) operator
resolves the four-dimensional sector with a totally real quartic coefficient
field. Only \(1,2,4,8,16,32,64,128,251\) have a single affine action in
the original golden generator on that entire four-dimensional sector.
The remaining 61 teeth at that level require the multiplicity-aware
packet construction. This is the exact finite boundary of the one-generator
E8 shell model tested below.

## 1. What “shell” means in this test

The shell is the existing intrinsic golden action of
[`GoldenWaveShellBridge`](../16_riemann_hypothesis/lean_rh_final/RHClose/GoldenWaveShellBridge.lean),
not a claim that every Hecke prime is a new spatial E8 dimension. Let
\(G\) be the two-dimensional generator with
\(G^2+G-I=0\), whose eigenvalues are
\(a_+=\varphi^{-1}\) and \(a_-=-\varphi\). For a golden orbit copy \(i\)
at level \(P\), its two actual Hecke waves determine the affine shell

\[
S_{P,i}(q)=c_I(P,i,q)I+c_G(P,i,q)G,
\]

when one pair of scalar coefficients is defined for that copy. The
coefficients are the unique affine interpolation of the two wave values.
In particular, \(S(1)=I\), \(S(2)=G\), and the ramified terminal action is
\(S(P)=\varepsilon_{P,i}I\), with \(\varepsilon_{P,i}=\pm1\).
These identities are the finite content of the shell bridge. Index 1 is
not a prime or a Hartnoll charged oscillator. At \(q=P\) the Hecke
operator is the Fricke/Atkin--Lehner involution; the ordinary unramified
quadratic Euler factor and its phase-angle formula apply only at
\(q<P\).

**General centralizer lemma.** Suppose the irreducible quadratic
\(g(x)=x^2+x-1\) occurs **once** in the characteristic polynomial of
\(B_2(P)\). Then \(E=\ker g(B_2(P))\) has rational dimension two, and
\(G=B_2(P)|_E\) generates the field
\(\mathbb Q[G]\cong\mathbb Q(\sqrt5)\). Every Hecke operator \(B_n(P)\)
commutes with \(B_2(P)\), hence preserves \(E\) and lies in

\[
\operatorname{Cent}_{\mathrm{End}_{\mathbb Q}(E)}(G)
=\mathbb Q[G]=\{c_I I+c_GG:c_I,c_G\in\mathbb Q\}.
\]

So the affine shell exists and is unique at **every Hecke index** \(n\)
for any simple-factor golden level; this is a linear-algebra theorem,
not just an extrapolation from the eleven tested levels. If the
commuting terminal operator squares to one, it is \(+I\) or \(-I\)
on this field line. At multiplicity two, the corresponding commutant
can contain matrices over \(\mathbb Q(\sqrt5)\) acting between copies;
the \(P=251,q=3\) calculation below exhibits such a non-scalar action.
The lemma concerns intrinsic Hecke shells. It does not construct their
metric packet embeddings into an E8 packing or the global RH limit.

For \(P=167\), the exact first rows are particularly transparent:

| Hecke index | Intrinsic shell | Effect on the two values |
|---:|---|---|
| 1 | \(I\) | identity control |
| 2 | \(G\) | \(\{\varphi^{-1},-\varphi\}\) |
| 3 | \(-I-G\) | conjugate values in the opposite order |
| 5 | \(-I\) | both values collapse to \(-1\) |
| 7 | \(G-2I\) | shifted golden pair |
| 167 | \(-I\) | terminal involution, distinct arithmetic role from \(q=5\) |

The phrase “opposite order” concerns the eigenvalues under \(T_3\): the
two eigenlines themselves are retained by the commuting Hecke operators.
For unramified prime \(q\), each eigenvalue \(a_{P,i,q}\) defines
\(a_{P,i,q}=2\sqrt q\cos\theta_{P,i,q}\). Its local polynomial
\(1-a_{P,i,q}u+qu^2\) is the charged-pair factor in the thesis's
Hartnoll--Yang comparison. The receipt saves the angles for every
real embedding at every prime tooth below \(P\); it does not assign a
chemical-potential angle to index 1, a prime power, or the bad prime \(P\).

## 2. All documented levels and the small-matrix controls

For a single quadratic orbit, each table entry \((c_I,c_G)\) means
\(S(q)=c_I I+c_GG\). A dash in the coefficient columns at \(P=251\)
means the *aggregate* four-dimensional sector is not one affine
polynomial in its \(q=2\) generator.

| \(P\) | \(H(P)\) | golden copies at 2 | prime teeth | all prime-power teeth | \(q=3\) | \(q=5\) | \(q=7\) | terminal sign |
|---:|---:|---:|---:|---:|---|---|---|:---:|
| 23 | 3 | 1 | 9 | 13 | \((-1,-2)\) | \((0,2)\) | \((2,2)\) | + |
| 67 | 6 | 1 | 19 | 28 | \((1,1)\) | \((1,-2)\) | \((0,-1)\) | + |
| 107 | 10 | 1 | 28 | 38 | \((-2,-1)\) | \((-2,-1)\) | \((-1,2)\) | - |
| 167 | 15 | 1 | 39 | 52 | \((-1,-1)\) | \((-1,0)\) | \((-2,1)\) | - |
| 191 | 17 | 1 | 43 | 57 | \((-1,0)\) | \((-1,-1)\) | \((-1,-1)\) | - |
| 199 | 17 | 1 | 46 | 60 | \((2,0)\) | \((3,0)\) | \((0,0)\) | + |
| 251 | 22 | 2 | 54 | 69 | quartic | quartic | quartic | - |
| 383 | 33 | 1 | 76 | 95 | \((-1,1)\) | \((1,1)\) | \((-3,-2)\) | - |
| 461 | 39 | 1 | 89 | 108 | \((-1,1)\) | \((1,2)\) | \((-2,-2)\) | - |
| 499 | 42 | 1 | 95 | 114 | \((1,2)\) | \((-3,-1)\) | \((-1,0)\) | - |
| 677 | 57 | 1 | 123 | 145 | \((-1,1)\) | \((1,2)\) | \((-1,2)\) | - |

**Cross-level incidence.** If \(P_j<P_i\) are two levels in this census,
the larger level's complete prime wave contains the lower golden prime
as an ordinary unramified tooth \(q=P_j\). The JSON receipt has all
\(\binom{11}{2}=55\) such rows, and every recorded coefficient
\(a_{P_i}(P_j)\) is nonzero. For example,
\(a_{67}(23)=4\varphi-3\), whereas \(T_{23}\) at level 23 is its
ramified terminal involution. This gives an exact, weighted directed
incidence between all eleven tested levels. It does not identify their
Brandt spaces or equate their Hecke eigenforms: the edge weight is the
higher level's eigenvalue at the lower prime, and uses no eigenvector
from the lower level. Level 251 has quartic
coefficients, so even a common quadratic scalar field is unavailable
for all rows.

The earlier [cross-level congruence test](../05_brandt_hamiltonian/sage/35_golden_forms_across_golden_levels_congruences.sage)
asks a stronger question by comparing common good-prime coefficients
between levels. For \(P=23,67\), its differences at tested primes
\(3\le q\le100\) generate an ideal of norm 11 in
\(\mathbb Z[\varphi]\); the other tested pairs of simple golden forms
have unit difference ideal. The newer
[all-prime follow-up](GOLDEN_LEVELS_23_67_EISENSTEIN_LINK_2026-09-19.md)
extends the finite scan to every prime \(q\le677\) at all eleven levels
and upgrades the exceptional pair to an all-coefficient Eisenstein
congruence via Sturm's theorem. It supplies no universal cross-level
intertwiner.
The [cross-level limit test](GOLDEN_PQ_CROSS_LEVEL_LIMIT_2026-09-19.md)
checks the direct-intertwiner question on all 55 pairs and states the
separate continuum limit obligation.

At \(P=23\), direct computation gives
\(\chi_{B_2(23)}=(x-3)(x^2+x-1)\): the module is exactly the photon
line plus one golden pair. At \(P=67\),

\[
\chi_{B_2(67)}=(x-3)(x-2)(x^2+x-1)(x^2+3x+1),
\]

and the \(x-2\) factor has a genuine one-dimensional \(T_2\)-eigenline.
These are useful small-matrix controls for the Lean certificates Tom is
porting. The full table retains the separate second quadratic at 67.

The sweep identifies each golden newform orbit through its actual
\(q=2\) minimal polynomial, including multiplicity. For every prime
\(q\le P\), it checks the saved coefficient against its exact minimal
polynomial and the real embeddings; for \(q<P\) it also checks the
Deligne bound. Every prime-power tooth satisfies the Hecke recurrence.
At \(q=1,2,3,5,7,P\), the actual Brandt matrix restricted to the
golden space agrees with the PARI newform polynomial, and every
available affine identity is checked as a **matrix equality**. The
entire \(q^e\le P\) shell is additionally checked against actual
Brandt matrices at the two small levels \(P=23,67\). The
terminal matrix squares to the identity and commutes with \(B_2(P)\)
at all eleven levels.

The directed orbit carrier is recorded separately. For example, the
primitive directed \(B_2(P)\)-cycle counts at lengths \(1,2,3\) are
\((2,5,7)\) for \(P=23\), \((1,11,4)\) for \(P=67\), and
\((4,23,10)\) for \(P=167\). These come from
\(1/\det(I-uB_2(P))\), as in [receipt 170](../11_qm_brandt_arithmetic/sage/170_euler_product_over_prime_flip_orbits.sage).
They are a different orbit index set from the icosian right-unit
classes, and the quadratic local-factor pencil is a different
determinant.

## 3. The multiplicity test at P = 251

Here \((x^2+x-1)^2\) divides \(\chi_{B_2(251)}\), so the golden
\(q=2\) space has dimension four. PARI's corresponding newform orbit
has a totally real quartic coefficient field, of discriminant 725,
containing \(\mathbb Q(\sqrt5)\). At \(q=3\) its minimal polynomial is

\[
x^4+2x^3-2x^2-3x+1.
\]

The semisimple \(q=2\) space is two-dimensional over
\(\mathbb Q(\sqrt5)\); its commutant is therefore
\(M_2(\mathbb Q(\sqrt5))\), rather than the field alone.
Thus \(T_3\) on the four-dimensional golden aggregate cannot equal
\(c_I I+c_G B_2\) for rational \(c_I,c_G\); the matrix test confirms
this directly. In fact the only affine indices among the identity and
all prime-power teeth \(\le251\) are
\(1,2,4,8,16,32,64,128,251\). The powers of two remain affine by
their Hecke recurrence from \(a_2\). Of the other teeth, 52 are
prime and 9 are nonprime prime powers; all 61 are recorded, with exact
coefficient polynomials, in the JSON receipt.

This does not rule out **two separately embedded two-dimensional
packets**. It shows why the copy index in the existing
[`GoldenPrimeWaveFamily`](../16_riemann_hypothesis/lean_rh_final/RHClose/InvoluteQToP.lean)
matters: the all-\(q\) splitting and its metric-corrected packet
embedding have to be supplied. The finite sweep identifies the
obstruction to using a single common \(\mathbb Q(\sqrt5)\)-affine
operator for the full multiplicity-two sector.
The [focused quartic-shell follow-up](P251_QUARTIC_GOLDEN_SHELL_2026-09-19.md)
checks every prime-power tooth at this level and the two real-packet
pairings.

## 4. What the E8 mirror does to the shell

The [icosian carrier receipt](sage/215_e8_mirror_on_icosian_hartnoll.sage)
constructs an integral order-five E8 matrix \(R_5\) and the integral
golden scalar-multiplication matrix \(S\) in the same FKN basis. It
checks

\[
R_5^5=I_8,\qquad S^2+S-I_8=0,\qquad R_5S=SR_5.
\]

For every affine tooth above, the eight-dimensional model
\(c_I I_8+c_GS\) therefore commutes with \(R_5\). The new sweep
checks that equality separately at **729** affine teeth, including the
eleven identity controls. At the remaining 61 teeth, all at \(P=251\),
the proposed one-generator E8 expression has no coefficients \(c_I,c_G\)
for the aggregate space. No commutation claim about an as-yet
unconstructed quartic E8 action is made.

At \(q=2\), receipt 215 also proves that \(R_5\) cycles the five
icosian right-unit classes and makes twelve five-cycles in each
60-element golden trace class. This is a symmetry **within a fixed
local Euler factor**: reduced trace, norm, and the Hartnoll phase are
constant along each cycle. At other affine teeth the scalar shell
operator is likewise unchanged by \(R_5\). This is a precise shell
symmetry, not a derivation of a changing chemical potential or an
action on a Heegner point.

There is also an **actual E8 lattice norm shell** at each selected index
\(q=1,2,3,5,7\). The companion receipt enumerates every lattice vector
with squared E8 norm \(2q\), then selects vectors whose quaternion
reduced norm is exactly the rational integer \(q\). The latter are the
vectors that can realize a local factor
\(\operatorname{Nrd}(1-u\alpha)=1-\operatorname{Trd}(\alpha)u+qu^2\).
The two shell notions are kept distinct: at \(q=1\) the Hecke action is
the identity, while the E8 first norm shell has 240 nonzero vectors.
For every integer \(n\ge1\), the existing
[E8 theta-series result](FIRST_PRINCIPLES_FANO_E8_KERR_PRIMES_2026-09-12.md)
counts the squared-norm-\(2n\) shell as \(240\sigma_3(n)\); in particular
every prime tooth \(q\) has \(240(1+q^3)\) lattice vectors. Thus the
**shell cardinality** is known at all \(q\le P\) without enumerating
each large shell. The reduced-norm, trace-class, and fivefold-orbit
stratifications below were enumerated at the five requested indices.

| \(q\) | E8 squared norm | full lattice shell | reduced-norm-\(q\) vectors | right-unit classes | \(R_5\) action on classes | \(P=167\) vectors per selected trace |
|---:|---:|---:|---:|---:|---|---:|
| 1 | 2 | 240 | 120 | 1 | one fixed class | 20 |
| 2 | 4 | 2,160 | 600 | 5 | one five-cycle | 60 |
| 3 | 6 | 6,720 | 1,200 | 10 | two five-cycles | 60 |
| 5 | 10 | 30,240 | 3,720 | 31 | one fixed class and six five-cycles | 240 |
| 7 | 14 | 82,560 | 6,000 | 50 | ten five-cycles | 60 |

For \(q=2,3,7\), the observed right-unit class counts are \(q^2+1\);
the ramified coefficient-field prime \(q=5\) has 31 classes in this
finite census. The table states exact enumerations, not a claimed
general local-class theorem. At \(P=167\), both real embeddings of
each selected Hecke trace occur equally often in the matching norm
shell. Each 20-, 60-, or 240-element trace class displayed in the last
column has no \(R_5\)-fixed element, so it splits into respectively
4, 12, or 48 five-cycles. At \(q=3\) the golden trace values exchange
order relative to \(q=2\); at \(q=5\) they collapse to \(-1\), and the
single trace class is correspondingly larger.

Across all eleven outer levels, the companion receipt compares the
two measured Hecke traces with these actual E8 shell trace classes.
All **41** selected unramified prime cases that stay in
\(\mathbb Q(\sqrt5)\) have at least one icosian representative of
reduced norm \(q\) for **each** real embedding, with equal positive
counts. The three exceptions are \((P,q)=(251,3),(251,5),(251,7)\):
their coefficients lie in the quartic field and are not reduced traces
of elements of the fixed quaternion algebra over \(\mathbb Q(\sqrt5)\).
This is an exact limit on that **icosian-element** realization, not a
prohibition on a larger E8 endomorphism or a refined packet.
Equality of the quadratic polynomial does not identify the rational
Brandt \(q\)-isogeny graph with the icosian right-unit quotient after
base change to \(\mathbb Q(\sqrt5)\); their local class counts and
valencies must be tracked separately.
The [norm-shell JSON](sage/_out/217_e8_norm_shell_PQ_bridge.json) contains
all 55 level/index comparisons, an explicit FKN-coordinate witness for
each represented trace, and the fivefold orbit profiles.

For the Heegner comparison, the receipt records the splitting symbols
\((D/P)\) for \(D=-20,-15,-43\) at each outer level. Those are exact
eligibility data. The height ratios and quadratic-twist phase shifts
already calculated at \(P=167\) in the
[Turok letter §9](../notes/Turok%20Correspondance/8_letter_to_send.md)
are separate from this shell symmetry; the sweep does not calculate
Heegner points or height ratios at the other ten levels.

The [existing level-167 Lean bridge](../16_riemann_hypothesis/lean_rh_final/RHClose/E8BrandtGolden167.lean)
certifies a metric-matched \(q=2\) E8-to-Brandt plane. The current
[`E8GoldenOrbitModel`](../16_riemann_hypothesis/lean_rh_final/RHClose/E8GoldenOrbitModel.lean)
handles a shell at every \((P,i,q)\) **conditional on** an actual
`GoldenPrimeWaveFamily` and metric packet family. Our finite sweep
provides exact tooth data and a common E8 shell symmetry where the
affine model exists. It does not instantiate those all-level structures,
establish Heegner-height dynamics, or prove an RH closure.

## Reproduce

From the repository root:

```sh
DOT_SAGE=/private/tmp/e8_h4_sage sage -python thesis_final/04_substrate/sage/215_e8_mirror_on_icosian_hartnoll.sage
DOT_SAGE=/private/tmp/e8_h4_sage sage -python thesis_final/04_substrate/sage/216_golden_PQ_shell_sweep.sage
DOT_SAGE=/private/tmp/e8_h4_sage sage -python thesis_final/04_substrate/sage/217_e8_norm_shell_PQ_bridge.sage
```

The first receipt contains the FKN basis, fivefold matrix, and
right-unit orbit action. The second contains all finite level/tooth
rows, exact polynomials, real embedding values, selected Brandt
controls, orbit counts, and source hashes. The third enumerates the
actual E8 norm shells and compares their quaternion trace classes
with the selected Hecke teeth. Existing thesis chapters and Lean
modules were used as inputs without editing them.
