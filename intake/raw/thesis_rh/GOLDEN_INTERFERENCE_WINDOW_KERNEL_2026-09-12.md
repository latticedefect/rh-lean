# Literal window interference: prime-ratio edges and the variance kernel

12 September 2026. Continuation of `GOLDEN_CROSS_PRIME_INTERFERENCE_2026-09-12.md`.
This note derives the cross terms for the actual Pólya jump vectors. The
finite algebra and the variance formula are proved below. The quadrature
receipt is exploratory numerical evidence, not a proof of RH or a certified
error bound. No Lean build was run.

## 1. Keep the arithmetic and window factors together

Write Phi for the existing positive Pólya kernel, and define

\[
d_a f(w)=\sqrt{\Phi(w)\Phi(w+a)}[f(w+a)-f(w)].
\]

Then \(\|d_a f\|_{L^2(dw)}^2\) is exactly the `weightedJump` in the
current Lean energy definition. Let S be a finite set of nonzero
von-Mangoldt teeth n, and \(a_n=\log n\). To avoid confusing a shift with
a Hecke eigenvalue, denote the latter by c_sigma(n). For now use raw
arithmetic Hecke eigenvalues and put their normalization into h_n:

\[
h_n=\sqrt{\Lambda(n)/\sqrt n}\quad\text{(raw convention)},
\qquad
h_n=\sqrt{\Lambda(n)/\sqrt n}/\sqrt n
\quad\text{(unitary weight-two convention)}.
\tag{1}
\]

The second convention corresponds to coefficients c_sigma(n)/sqrt(n).
Changing between these conventions without changing h_n would change the
form. The standard Petersson delta-normalized trace uses the second
coefficient convention; the recorded golden coefficient tables use raw
coefficients.

For nonnegative normalized embedding weights omega_sigma, define

\[
K_{mn}=\sum_\sigma\omega_\sigma c_\sigma(m)c_\sigma(n),\qquad
t_n(w)=h_n\sqrt{\Phi(w+a_n)}.
\]

The exact complete Born form is

\[
B_S(f)=\int\Phi(w)\sum_{m,n\in S}K_{mn}t_m(w)t_n(w)
[f(w+a_m)-f(w)][f(w+a_n)-f(w)]\,dw.
\tag{2}
\]

This is the finite `GlobalPeterssonLift` contraction specialized to the
literal window vectors. It is nonnegative because K is a Gram matrix.
For smooth compact windows all the finite integrals converge; alternatively
Cauchy--Schwarz bounds each cross term by the two existing jump norms.

The earlier finite identity \(\langle T_2u,T_3v\rangle=-\langle u,v\rangle\)
therefore supplies the coefficient -1 of the cross-window pairing. It
does not replace \(\langle d_{\log2}f,d_{\log3}f\rangle\) by a variance.
For example, in a tensor realization the cross pairing is
\(-\|\psi\|^2\langle d_{\log2}f,d_{\log3}f\rangle\), with the h factors
also retained. This is exactly where the window geometry enters.

## 2. Exact conversion from common-base edges to endpoint edges

At fixed w, write z_0=f(w), z_n=f(w+a_n). For every real symmetric K,

\[
\boxed{\sum_{m,n}K_{mn}t_mt_n(z_m-z_0)(z_n-z_0)
=\sum_m t_m(Kt)_m(z_m-z_0)^2
-\sum_{m<n}K_{mn}t_mt_n(z_m-z_n)^2.}
\tag{3}
\]

Proof: separate the diagonal and use, for each unordered pair,

\[
2(z_m-z_0)(z_n-z_0)
=(z_m-z_0)^2+(z_n-z_0)^2-(z_m-z_n)^2.
\]

The coefficient of the m-th base edge becomes
\(K_{mm}t_m^2+\sum_{n\ne m}K_{mn}t_mt_n=t_m(Kt)_m\), proving (3).
The same statement holds for complex z with absolute squares and real parts.

Multiplying (3) by Phi(w) and integrating gives an exact alternative form
of (2), not an inequality or a deletion of cross terms. A negative K_mn
creates a positive edge between the two shifted endpoints. Its displacement
is \(a_n-a_m=\log(n/m)\).

At level 167, \(K_{23}=-1\) for any normalized positive weighting of
the two golden embeddings. The associated cross contribution is exactly

\[
\begin{aligned}
-2h_2h_3\langle d_{\log2}f,d_{\log3}f\rangle
={}&h_2h_3\int\Phi(w)\sqrt{\Phi(w+\log2)\Phi(w+\log3)}\\
&\quad\cdot\big\{[f(w+\log3)-f(w+\log2)]^2\\
&\qquad-[f(w+\log2)-f(w)]^2-[f(w+\log3)-f(w)]^2\big\}\,dw.
\end{aligned}
\tag{4}
\]

Thus negative interference creates a positive log(3/2) edge and precisely
specified negative corrections to the two original legs. Retaining all
three terms is essential. In endpoint coordinates x=w+log(m), the
coefficient of a general ratio edge is

\[
-K_{mn}h_mh_n\Phi(x-\log m)
\sqrt{\Phi(x)\Phi(x+\log(n/m))}.
\tag{5}
\]

These conductances are fixed by the arithmetic coefficients and Phi. K
being positive semidefinite does not imply every conductance in (3) is
positive. Positivity of the whole form is guaranteed by its original square.

The related weighted difference identity is also exact. For a<b,

\[
d_bf(w)-\sqrt{\frac{\Phi(w+b)}{\Phi(w+a)}}d_af(w)
=\sqrt{\frac{\Phi(w)}{\Phi(w+a)}}d_{b-a}f(w+a).
\tag{6}
\]

Expanding both sides proves it. Strict positivity of Phi makes the ratios
defined. Formula (6) specifies the required change of weight when moving a
difference from the common base to the shifted endpoint.

## 3. The exact continuum kernel to compare against

The existing probability measure is
\(d\nu(x)=\rho(x)dx\), where
\(\rho(x)=4\cosh(x/2)\Phi(x)\) and \(\int\rho=1\).
For every real f in L2(nu), expansion and Fubini give

\[
\operatorname{Var}_\nu(f)=\frac12\iint\rho(x)\rho(y)
[f(y)-f(x)]^2\,dx\,dy.
\]

Consequently

\[
\boxed{\frac18\operatorname{Var}_\nu(f)
=\iint\Phi(x)\Phi(y)\cosh(x/2)\cosh(y/2)
[f(y)-f(x)]^2\,dx\,dy.}
\tag{7}
\]

The factors are fixed: the product of the two 4's cancels the 16 in the
variance formula after division by eight. Equivalently, by symmetry of
the integrand and the substitution y=x+u,

\[
\boxed{\frac18\operatorname{Var}_\nu(f)
=\int_0^\infty\!\int_{\mathbb R}\Phi(x)\Phi(x+u)
\left[\cosh(x+u/2)+\cosh(u/2)\right]
[f(x+u)-f(x)]^2\,dx\,du.}
\tag{8}
\]

Here \(2\cosh(x/2)\cosh((x+u)/2)=\cosh(x+u/2)+\cosh(u/2)\).
Evenness of f is not needed for these variance identities, although the RH
application is to the existing even-window core.

For comparison, the existing energy is

\[
\mathcal D_\Phi(f)=\int_0^\infty\!\int_{\mathbb R}
\Phi(x)\Phi(x+u)\frac{e^{-u/2}}{1-e^{-2u}}
[f(x+u)-f(x)]^2\,dx\,du
+\sum_n\frac{\Lambda(n)}{\sqrt n}\|d_{\log n}f\|^2.
\tag{9}
\]

Thus the archimedean part of D minus V/8 has the explicit signed kernel

\[
\Phi(x)\Phi(x+u)\left[
\frac{e^{-u/2}}{1-e^{-2u}}-\cosh(x+u/2)-\cosh(u/2)\right].
\tag{10}
\]

Equations (3)--(5) identify exactly which endpoint interactions the complete
golden amplitude can contribute to this comparison. The prime-ratio edges
are discrete in displacement for a finite support; (8) is a continuum
kernel. No equality between them, no limiting density theorem, and no
permission to discard the changed base edges follows from the algebra.

## 4. Bounded numerical probe on the actual windows

`sage/golden_window_interference_2026_09_12.py` evaluates (2)--(4) for the
twelve recorded level-167 primes 2 through 37, using both raw and unitary
coefficient conventions. This is that recorded prime support, not the full
prime-power support. The windows are

\[
f_{R,k}(x)=\begin{cases}
\exp(1-1/(1-(x/R)^2))\cos(kx),& |x|<R,\\
0,& |x|\ge R,
\end{cases}
\]

with R=0.35,0.7,1.4,2.8 and k=0,4,12. They are smooth even compact windows.
The probe uses eight terms of the even-reflected Phi series, domain [-6,6],
and trapezoidal meshes 0.002 and 0.001. It obtains probability mass
1.000000000000334 and maximum mesh discrepancy 4.39e-13 among the tested
variance, Born, cross-23 and ratio-edge quantities. This mesh agreement is
not a rigorous truncation or quadrature error bound.

All 24 window/convention cases on each mesh satisfy the rearranged full
form and the three-term identity (4) to floating-point tolerance. For the
unitary convention, the negative cross-23 contribution divided by V/8
ranges approximately from 0.0000578 to 0.007369. The complete finite Born
form divided by V/8 ranges from 0.007585 to 0.167491. These numbers have no
fitted global scale or claim of canonical cross-level normalization.

They show that the single packet's literal cross term cannot be identified
as the variance with a fixed factor on these windows. They do not rule out
the proposed complete arithmetic/archimedean interference mechanism.

The result of this step is a concrete kernel comparison: the golden
coefficient identity produces (4), while the required variance is exactly
(7)--(8). A continuation should compute the remaining arithmetic and
archimedean contributions in those same coordinates, retaining both the
ratio edges and the modified base edges. Substituting an arbitrary
window-to-automorphic isometry would bypass that calculation rather than
perform it.

Receipt: `sage/_out/golden_window_interference_2026_09_12.json`.

## 5. A shared reflection forces midpoint alignment among translations

The previous sections used common-base vectors d_a(w). Their diagonal
energies are the prescribed ones, but diagonal energies do not determine
the relative placement of vectors before interference. There is a specific
symmetry condition worth imposing: every prime contribution should be odd
under the same reflection R:h(t) -> h(-t), on the even-window core.

For even Phi and f, direct substitution gives

\[
d_a(-t)=-d_a(t-a).
\tag{11}
\]

Thus the common-base vectors have length-dependent reflection centres.
Define instead

\[
\boxed{D_af(t)=d_af(t-a/2)
=\sqrt{\Phi(t-a/2)\Phi(t+a/2)}
[f(t+a/2)-f(t-a/2)].}
\tag{12}
\]

Translation invariance of Lebesgue measure proves
\(\|D_af\|_2^2=\|d_af\|_2^2\), while (11) proves
\(D_af(-t)=-D_af(t)\). Therefore all these vectors share the same odd
reflection parity, and their complete squared wave is even.

Midpoint placement is forced *within the class of translations*, once
that shared-reflection requirement is imposed. To see this, set
\(e_a(t)=d_af(t+c)\). Equation (11) implies
\(e_a(-t)=-d_af(t-c-a)\). Oddness therefore requires d_a to be invariant
under translation by 2c+a. For a nonzero compact even window and a>0,
d_a is compactly supported and nonzero: otherwise f would be a-periodic,
which is impossible for a nonzero compactly supported function. Such a
function cannot have a nonzero translation period. Hence c=-a/2.

This is an exact coordinate-selection result. It is not yet an arithmetic
intertwining theorem identifying R with the finite Brandt Fricke operator.
Also, translations chosen separately for each tooth preserve individual
norms but generally change cross inner products. The centered and
common-base Born forms are different candidate assemblies; they must not
be declared equal merely because their diagonal energies agree.

## 6. Centered interference couples half-ratios and half-products

For a=log(2), b=log(3), denote

\[
U=f(t+a/2),\quad V=f(t-a/2),\quad
X=f(t+b/2),\quad Y=f(t-b/2),
\]

and let
\(Q_{a,b}(t)=\sqrt{\Phi(t-a/2)\Phi(t+a/2)\Phi(t-b/2)\Phi(t+b/2)}\).
The elementary identity

\[
-2(U-V)(X-Y)
=(U-X)^2+(V-Y)^2-(U-Y)^2-(V-X)^2
\]

proves the exact weighted formula

\[
\boxed{-2h_2h_3\langle D_af,D_bf\rangle
=h_2h_3\int Q_{a,b}(t)
\big[(U-X)^2+(V-Y)^2-(U-Y)^2-(V-X)^2\big]dt.}
\tag{13}
\]

The positive terms span distance (b-a)/2=log(3/2)/2, approximately
0.2027325541. The negative terms span distance (a+b)/2=log(6)/2,
approximately 0.8958797346. Both pairs are exchanged internally by the
shared reflection. All four weights are the same Q_ab within this identity.
The half-ratio terms cannot be kept while deleting the half-product terms.

This is the centered version of the interference calculation. It follows
from the same level-167 arithmetic coefficient K_23=-1, with no change to
the golden coefficients and no fitted scale.

## 7. Put the archimedean and variance terms in the same coordinates

In (8), substitute t=x+u/2. Equations (8)--(9) become

\[
\frac18\operatorname{Var}_\nu(f)
=\int_0^\infty\!\int_{\mathbb R}
[\cosh t+\cosh(u/2)]\,|D_uf(t)|^2\,dt\,du,
\tag{14}
\]

\[
\mathcal D_\Phi(f)
=\int_0^\infty k(u)\|D_uf\|_2^2du
+\sum_n\beta_n\|D_{\log n}f\|_2^2,
\quad k(u)=\frac{e^{-u/2}}{1-e^{-2u}},\quad
\beta_n=\frac{\Lambda(n)}{\sqrt n}.
\tag{15}
\]

Thus the complete target in these reflection-compatible coordinates is

\[
\mathcal D_\Phi(f)-\tfrac18\operatorname{Var}_\nu(f)
=\int_0^\infty\!\int[k(u)-\cosh t-\cosh(u/2)]|D_uf(t)|^2dtdu
+\sum_n\beta_n\|D_{\log n}f\|_2^2.
\tag{16}
\]

This is an exact reformulation of the existing target. The bracket is
signed. The desired argument must handle the total form, rather than
requiring a selected prime cross term to equal all of V/8.

The new probe `sage/golden_centered_interference_2026_09_12.py` checks
midpoint norm preservation, common odd parity, and (13) on the twelve
windows from section 4. It also evaluates the actual continuum terms
(14)--(15) on four of those windows. It uses equal embedding averaging for
the golden comparison and the unitary coefficient convention from (1).
The literal prime energy in (15) uses every prime-power tooth through 167
with its original beta_n, not the twelve-prime golden support.

For continuum integration it uses t in [-4,4], u in (0,5), trapezoidal
t meshes 0.002/0.001 and Gauss--Legendre u quadrature with 256/512 nodes.
The same eight-term even-reflected Phi evaluation is used. Maximum absolute
difference between these two continuum runs is 4.59e-14. The direct
variance and the midpoint integral (14) differ by at most 1.31e-14 in the
finer run. These are floating-point consistency checks, not rigorous tail
or quadrature bounds.

All entries below are divided by V/8:

| Window (R,k) | Archimedean energy | Prime energy through 167 | Sum minus target |
|---|---:|---:|---:|
| (0.35,0) | 1.0113878671 | 0.0426755625 | 0.0540634297 |
| (0.7,0) | 0.7728827105 | 0.2276828019 | 0.0005655124 |
| (1.4,0) | 0.7748482940 | 0.2271251701 | 0.0019734641 |
| (1.4,12) | 1.3528606380 | 0.0616837607 | 0.4145443987 |

For example, on (R,k)=(0.7,0), the archimedean deficit is about 22.7117%
of V/8 and the prime contribution is about 22.7683%. The normalized
negative centered 2--3 cross contribution is about 2.0555% on that window;
it is not the entire deficit. On oscillatory windows that cross contribution
can change sign. None of these finite observations establishes an
all-window bound or an arithmetic identification of the centered lift.

The mathematical progress is the common reflection, the exact
half-ratio/half-product identity, and the joint expression (16). These put
the proposed interference mechanism and the full target in one coordinate
system. The remaining claim is to derive the required positive total
remainder from the actual arithmetic realization, not to assume positivity
of the signed bracket or to infer it from these sampled windows.

Receipt: `sage/_out/golden_centered_interference_2026_09_12.json`.

## 8. The two reflections form a canonical diagonal involution

There is no need to identify the analytic reflection with the arithmetic
Fricke operator. They act on separate factors. For a Fricke-odd golden seed
and the midpoint tooth vectors (12), the complete cell-by-window amplitude

\[
\boldsymbol\Psi_{P,S}(i,t)
=\sum_{n\in S}(T_n\psi_P)(i)D_{\log n}f(t)
\]

satisfies

\[
(W_P\otimes 1)\boldsymbol\Psi_{P,S}=-\boldsymbol\Psi_{P,S},\qquad
(1\otimes R)\boldsymbol\Psi_{P,S}=-\boldsymbol\Psi_{P,S},
\]

and therefore

\[
\boxed{(W_P\otimes R)\boldsymbol\Psi_{P,S}=\boldsymbol\Psi_{P,S}.}
\tag{17}
\]

Thus the arithmetic and analytic oddities meet as the `(-,-)` sector of a
tensor product; the diagonal product is even. This is stronger and cleaner
than postulating an intertwiner identifying the two involutions. Squaring the
amplitude is even under each factor separately and retains every cross-tooth
term.

This finite symmetry is now formalized in
`lean_rh_final/RHClose/InvolutedBornWave.lean`. The declarations
`fiberedCompleteHeckeWave_window_odd`, `endpointOnCell_neg`,
`fiberedCompleteHeckeWave_diagonal_even`, and `midpointJump_odd` prove (17).
The declarations `negative_cross_eq_halfRatio_sub_halfProduct` and its
weighted version formalize the four-endpoint identity in (13). Three further
declarations combine the golden phase, endpoint interference and unequal
embedding square into

\[
\frac{w_+\|A_+\|^2+w_-\|A_-\|^2}{w_++w_-}
=-\frac18\langle Z,W_PZ\rangle
+\left[\frac78\|Z\|^2+
\frac{4w_+w_-}{(w_++w_-)^2}\|rY\|^2\right],
\tag{18}
\]

with the bracketed remainder proved nonnegative for positive embedding
weights. A serialized Lean 4.28 check with two threads and 6144 MiB completed
successfully; all nine new declarations print only `propext`,
`Classical.choice`, and `Quot.sound`, with no `sorryAx`.

## 9. First complete prime-power falsifier at level 167

`sage/golden_complete_centered_wave_2026_09_12.sage` forms the midpoint-aligned
wave before squaring using **all 52 prime-power teeth** `Q^e <= 167`, the two
real embeddings of the actual level-167 golden packet, and the fixed unitary
coefficient convention

\[
\sqrt{\Lambda(n)/\sqrt n}\;a_n/\sqrt n.
\]

It also separates the exact embedding square

\[
\frac{\|A_+\|^2+\|A_-\|^2}{2}=\|X\|^2+5\|Y\|^2.
\tag{19}
\]

The numerical decomposition error is at most `1.1e-19` on the four probed
windows. The `5||Y||^2` term is manifestly nonnegative. However, the full
one-packet Born square supplies only about `0.60`--`0.79` of the literal prime
energy on those windows, and the rational trace square `||X||^2` supplies only
about `0.0054`--`0.0366` of `Var_nu(f)/8`. On the two smooth windows where the
archimedean contribution is deficient, the entire off-diagonal interference
supplies only about `9.18%` and `14.48%` of that deficit.

This is a falsifier for the shortcut “one level-167 golden packet is the
variance.” It is **not** a falsifier for the global proposal. The proposal
requires the complete cross-level/full-sector square over the golden levels,
with the photon projection normalized by the golden `1/8` and the other even
channels retained as the nonnegative remainder. Receipt:
`sage/_out/golden_complete_centered_wave_2026_09_12.json`. The receipt is
floating-point and uses the same uncertified continuum quadrature as section
7; it proves no tail estimate, all-level limit, or RH statement.
