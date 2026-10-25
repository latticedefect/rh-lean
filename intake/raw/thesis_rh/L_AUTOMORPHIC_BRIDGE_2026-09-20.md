# The signed Heegner to Eisenstein automorphic bridge

20 September 2026. A focused source map for the L-function crossing needed by
the golden Brandt / Pólya route. This is Tom Blackburn's construction under
audit, not a claim that the Riemann hypothesis has been proved.

## The exact arrows at one level

Fix prime level \(P\), a weight-two Hecke eigenform \(f\) in the cuspidal
Brandt packet, and a good inner prime \(q\ne P\). Jacquet–Langlands gives the
automorphic meaning of the common Hecke eigenpacket; the active Lean file
[`JacquetLanglandsAdelicLift`](lean_rh_final/RHClose/JacquetLanglandsAdelicLift.lean)
already proves its finite simultaneous symmetric decomposition, while its
concrete adelic realization remains an input. The local Hartnoll charged-pair
factor is the same algebraic factor
\(1-a_f(q)q^{-s}+q^{1-2s}\) used by \(L(f,s)\).

The signed Kohnen series supplies coefficients \(c_f(D)\) for Heegner
discriminants. At \(P=167\), [receipt 110](../11_qm_brandt_arithmetic/sage/_out/110_kohnen_coefficients_are_the_heegner_multipliers.json)
has \(c(-15)=-\varphi\), \(c(-20)=1\), and the signed cross pairing relative
to the reference line is \(-\varphi\) at the Kohnen-\(\varphi\) place. The
[exact Brandt check](sage/_out/355_signed_heegner_brandt_packet.json)
matches that place to \(a_2=\varphi-1\), \(a_3=-\varphi\),
\(a_5=-1\), \(a_7=\varphi-3\). Gross–Zagier relates individual
Néron–Tate heights to \(L'(f,1)L(f\otimes\chi_D,1)\), while
Gross–Kohnen–Zagier organizes the **signed** divisors into a
weight-\(3/2\) modular generating series. The global character
\(\chi_D\) changes the local Euler phases and the height eligibility;
it does not multiply the fixed Brandt action \(T_q y_D=a_f(q)y_D\) by
\(\chi_D(q)\).

## The direct vector-valued bridge on \(X_0(167)\)

The [Du–Yang arithmetic theta construction](https://arxiv.org/html/1801.01819v1)
uses the trace-zero quadratic space with \(Q(w)=N\det w\) and dual-lattice
cosets \(\mu\in L^\sharp/L\). A vector can be written

\[
 w(a,b,c)=\begin{pmatrix}b/(2N)&-a/N\\c&-b/(2N)\end{pmatrix},
 \quad Q(w)=ac-b^2/(4N),
 \quad D=b^2-4Nac=-4NQ(w).                         \tag{V}
\]

Unlike the integral-index scalar cycles below, this vector-valued series
admits rational indices \(n=|D|/(4N)\) and retains the class
\(b\bmod 2N\). The exact
[level-167 lattice receipt](sage/_out/359_vector_heegner_classes_167.json)
finds

| \(D\) | \(b\bmod334\) | \((a,b,c)\) | \(n=Q(w)\) | \(c_f(D)\) |
|---:|---:|---:|---:|---:|
| \(-15\) | \(\pm73\) | \((1,73,8)\) | \(15/668\) | \(-\varphi\) |
| \(-20\) | \(\pm100\) | \((1,100,15)\) | \(5/167\) | \(1\) |

Both discriminants are fundamental and split at 167. The receipt checks
the dual-lattice pairings and the congruences
\(73^2\equiv-15\) and \(100^2\equiv-20\pmod{668}\), and verifies
the primitive quadratic forms \([1,73,1336]\) and
\([1,100,2505]\) have discriminants \(-15\) and \(-20\), and
the signed product \(c_f(-15)c_f(-20)=-\varphi\). The \(\pm b\)
cosets retain the orientation choice. In fact the standard Fricke
matrix \(\left(\begin{smallmatrix}0&-1\\N&0\end{smallmatrix}\right)\)
conjugates \(w(a,b,c)\) to \(w(c,-b,a)\), exchanging the two
\(\mu\)-classes; the receipt checks this exactly. The golden form's
Fricke-\(+1\) sector can take an even combination of those classes,
but the negative multiplier \(c_f(-15)\) is determined by the
Hecke/Newform projection, not by simply choosing \(-b\).

For the paper's **untwisted parameter** \(\Delta=1\), its arithmetic
theta series has an Eisenstein degree and an explicit Hodge pairing:

\[
 \deg\widehat\phi_{1,r}=\frac{2}{\varphi(N)}\mathcal E_L(\tau,1),
 \quad
 \langle\widehat\phi_{1,r},\widehat\omega_N\rangle
 =\frac{1}{\varphi(N)}\left(
 \mathcal E_L'(\tau,1)
 -\sum_{p\mid N}\frac{p}{p-1}\mathcal E_L(\tau,1)\log p\right).
 \tag{DY}
\]

Here \(\varphi(N)\) denotes Euler's totient, not the golden ratio.
At prime \(N=167\), the bad-place correction is explicitly
\((167/166)\log167\,\mathcal E_L\). Du–Yang also identify the generic
Jacobian component as a weight-\(3/2\) cuspidal generating series
and prove arithmetic modularity (their Theorems 1.3 and 1.6).
This is a direct fixed-level **cusp plus Eisenstein** carrier with the
correct discriminant slots, not yet an identification of its
golden-projected coefficients with receipt 110's normalization.
The paper's \(\Delta>1\) twist uses a separate **positive** fundamental
discriminant/genus character; it is not the negative Heegner index \(D\)
above, and in that case the Hodge formula has an Eisenstein **value**
rather than the derivative in (DY).

The fixed-level Hecke projection is already a published theorem,
not a new hypothesis. [Bruinier–Ono, Theorem 1.3 / 7.7](https://arxiv.org/html/0710.0283v2)
proves that the \(f\)-isotypical Heegner-divisor generating series
factors as

\[
 A^f(\tau)=g_f(\tau)\otimes y_f,
 \tag{BO}
\]

with \(g_f\) a weight-\(3/2\) Hecke eigenform and \(y_f\) a single
Jacobian class. Their proof uses the common Hecke eigenlaws and
multiplicity one; for the untwisted parameter \(\Delta=1\) they cite
Gross–Kohnen–Zagier as the earlier form of this result. Du–Yang
identify their arithmetic theta series' **generic Jacobian component**
with this Heegner divisor series. Thus the negative discriminant
coefficients and their signs belong to one automorphic packet.
After normalizing \(c_f(-20)=1\) as in receipt 110, the
\((-15,-20)\) ratio is \(-\varphi\). Gross–Zagier then supplies the
Néron–Tate scale from \(L'(f,1)L(f\otimes\chi_D,1)\) at each real
place. This establishes the fixed-level automorphic **shape** of the
signed height Gram. Identifying its absolute scalar with the
reciprocal-Eichler Brandt metric is a separate normalization step.
The Hodge pairing (DY) describes the Eisenstein/degree side of the
arithmetic series; it does not itself evaluate the signed
cuspidal–cuspidal height pairing in (BO). That requires the
cusp-to-cusp arithmetic inner-product theorem below. Reading the
Hodge derivative as the signed \(-\varphi\) cross term would skip
exactly the needed projection and bilinear operation.

That fixed-level **inner-product step is now sourced as well**.
[Du, Theorems 0.10–0.11](https://arxiv.org/html/2412.00688)
identifies the arithmetic theta lift of a weight-\(3/2\) cusp form
with its Mordell–Weil component and states, for its compatible
Shimura-lift newform \(G\),

\[
 \big\langle\widehat\theta_{\Delta,r}(g),
     \widehat\theta_{\Delta,r}(g)\big\rangle_{NT}
 =\frac{2\|g\|_{Pet}^{2}\sqrt{N|\Delta|}}{\pi}
      L'(G\otimes\chi_\Delta,1).
 \tag{AIPF}
\]

At \(N=167,\Delta=1\), its right side is
\(2\|g\|_{Pet}^{2}\sqrt{167}\,L'(G,1)/\pi\).
In the common normalization where (BO) reads
\(A^G=g\otimes y_G\), Petersson pairing with \(g\) gives
\(\widehat\theta(g)=\|g\|_{Pet}^{2}y_G\), hence
\(\langle y_G,y_G\rangle_{NT}
 =2\sqrt{167}\,L'(G,1)/(\pi\|g\|_{Pet}^{2})\).
This is an **absolute Néron–Tate scale in the source's conventions**.
Before inserting it into RHClose, the vector-valued \(g\) must be
normalized against receipt 110's scalar \(c(-20)=1\), and its height
pairing must be compared with the reciprocal-Eichler Brandt metric.
The theorem is in a research preprint; this audit has checked the
statement and hypotheses, not independently rebuilt its proof.

### An exact Hecke coordinate bridge at 167

The [new exact receipt](sage/362_kohnen_brandt_hecke_intertwiner_167.sage)
computes the two-dimensional kernel of \(T_2^2+T_2-I\) in the actual
15-dimensional `BrandtModule(167)` and the two-dimensional golden
supplier cut out by \(T(9)^2+T(9)-I\) in PARI's 14-dimensional
Kohnen plus space of \(S_{3/2}(668)\). In the rational bases returned
by those two algorithms, the intertwiner \(S\) is **exactly \(I_2\)**:

\[
 T_3^{B}=T(9)^{K}=
 \begin{pmatrix}-1&1\\1&0\end{pmatrix},\qquad
 T_5^{B}=T(25)^{K}=-I,
\]
\[
 T_7^{B}=T(49)^{K}=-T_3^{B}-3I,\qquad
 T_{11}^{B}=T(121)^{K}=0,\qquad
 T_{13}^{B}=T(169)^{K}=T_3^{B}-2I.
 \tag{H167}
\]

The endpoint Brandt action is \(T_{167}^{B}=-I\). Every displayed
matrix equality, invariance assertion, and intertwining equation was
checked over \(\mathbf Q\); the [JSON certificate](sage/_out/362_kohnen_brandt_hecke_intertwiner_167.json)
records the matrices. The Brandt reciprocal-Eichler Gram matrix
restricted to this basis is \(2I_2\), so its pullback under \(S\) is
also \(2I_2\). This is a finite Hecke module identification for the
five tested good primes. The two independently chosen algorithmic
bases happen to align; \(S=I_2\) is not a basis-free geometric
identification.

The rational intertwiner space has dimension **two**. Indeed,
\(T_3\) has irreducible polynomial \(x^2+x-1\), so its commutant on
the packet is \(\mathbf Q(\sqrt5)\). Multiplying \(S\) by a nonzero
element of this field preserves all the displayed Hecke equations
and rescales the two real eigenlines by conjugate factors. Thus
the matching operators and \(2I_2\) Brandt Gram do **not** determine
the signed Heegner divisor map, the Petersson Gram, or the
Néron–Tate scale. The coefficient-normalized \(D=-20\) Heegner class
and the scalar-to-vector factor \(\kappa\) must select the arithmetic
map before (AIPF) can be compared to the Brandt pairing. The
published Shimura/Jacquet–Langlands correspondence supplies the
automorphic framework; (H167) checks these five good primes, not
all-good-prime equality for this chosen coordinate map.

### The other strict golden levels

The level-167 identity matrix is basis-specific. The
[exact Brandt census](sage/_out/364_strict_golden_brandt_matrix_census.json)
now covers all eleven strict \(x^2+x-1\) levels below \(1000\):
\(23,67,107,167,191,199,251,383,461,499,677\). Ten have a
two-dimensional golden block; \(251\) has dimension four. The
level list comes from [receipt 134b's all-prime scan](../11_qm_brandt_arithmetic/sage/134b_golden_fenceposts_to_1000.sage),
rerun here over 163 primes in the range with Brandt dimension at
least two. The ramified endpoint acts by \(+I\) at \(23,67,199\)
and by \(-I\) at the other
eight. The census checks the rational \(T_2,T_3,T_5,T_7,T_{11}\)
matrices and their reciprocal-Eichler self-adjointness at every one
of these levels.

The [cross-level Kohnen receipt](sage/363_cross_level_kohnen_brandt_intertwiners.sage)
has exact invertible intertwiners for the following levels. Each row
checks \(T(q^2)\leftrightarrow T_q\) at \(q=3,5,7\), with \(q=11\)
also checked at \(199\); (H167) additionally checks \(11,13\) at
\(167\). The displayed \(S\) depends on the rational bases returned
by the two systems.

| \(P\) | Golden dimension | Endpoint | One rational \(S\) |
| ---: | ---: | :---: | --- |
| 23 | 2 | \(+I\) | \(\left(\begin{smallmatrix}1&0\\-1&-1/2\end{smallmatrix}\right)\) |
| 67 | 2 | \(+I\) | \(\operatorname{diag}(1,-1/2)\) |
| 107 | 2 | \(-I\) | \(I_2\) |
| 167 | 2 | \(-I\) | \(I_2\) |
| 191 | 2 | \(-I\) | \(\left(\begin{smallmatrix}1&0\\-1&1\end{smallmatrix}\right)\) |
| 199 | 2 | \(+I\) | \(\left(\begin{smallmatrix}1&0\\-1&-1/2\end{smallmatrix}\right)\) |
| 251 | 4 | \(-I\) | invertible \(4\times4\), determinant \(1\) |
| 383 | 2 | \(-I\) | \(\left(\begin{smallmatrix}1&0\\9/4&-11/4\end{smallmatrix}\right)\) |
| 461 | 2 | \(-I\) | \(\left(\begin{smallmatrix}1&0\\2&1\end{smallmatrix}\right)\) |
| 499 | 2 | \(-I\) | \(\left(\begin{smallmatrix}1&0\\3&5\end{smallmatrix}\right)\) |

At \(199\), the first three tested operators are scalar on the
golden block: \(T_3=2I,T_5=3I,T_7=0\). The \(q=11\) tooth is the
first one in this check that separates its eigenlines. At \(251\),
the repeated \(T_2\) golden factor forms a **four-dimensional** Hecke
packet. The \(T_3\) polynomial is irreducible over \(\mathbf Q\):
\(x^4+2x^3-2x^2-3x+1\), and the exact restricted operators satisfy
\(T_3^2+T_3=I-T_2\). Over \(\mathbf Q(\sqrt5)\), that quartic factors
as \((x^2+x-\varphi^2)(x^2+x-\varphi^{-2})\). Thus a universal
\(2\times2\) change of basis would miss this level. The
[matrix receipt](sage/_out/363_cross_level_kohnen_brandt_intertwiners_latest.json)
contains the full \(4\times4\) intertwiner.

The Brandt census also gives a direct cross-level comparison. At both
\(461\) and \(677\), \(T_3=-I+T_2\) and \(T_5=I+2T_2\) on the golden
plane, while their \(T_7\) actions differ:
\(-2I-2T_2\) and \(-I+2T_2\), respectively. They share the first
two displayed prime teeth after \(2\), but are not the same complete
Hecke eigenpacket. This is finite common structure, not a cross-level
communication theorem.

### The magic/Wick swap and the all-prime half-line

The [exact swap receipt](sage/_out/365_golden_swap_all_prime_algebra.json)
starts with the \(q=2\) angular deficit
\(\delta=\tan^2\theta_{\rm Wick}-\tan^2\theta_{\rm magic}
=\varphi^2-2=\varphi^{-1}\). Its golden-field conjugate is
\(\delta^\sigma=-\varphi\); their trace and norm are both \(-1\).
Consequently the minimal polynomial of the **two-place angle gap** is
\(x^2+x-1\), the strict golden \(T_2\) factor at each of the eleven
levels in the census.

On each of the ten two-dimensional golden blocks, every rational
Hecke \(T_q\) commutes with \(T_2\). The centralizer of an irreducible
quadratic operator in dimension two is exactly
\(\mathbf Q[T_2]\), so for **every** Hecke index, not just the tested
teeth, \(T_q=a_{P,q}I+b_{P,q}T_2\) with rational coefficients.
Its two eigenvalues are Galois conjugates. This supplies the
within-level all-\(q\) swap algebra; the Hecke recurrence propagates
it to prime powers. It does not identify the coefficients at
different outer levels \(P\).

The \(P=251\) multiplicity is a genuine qualification. Its full
four-dimensional Hecke field is \(\mathbf Q[T_3]\), with irreducible
quartic \(x^4+2x^3-2x^2-3x+1\) and
\(T_2=I-T_3^2-T_3\). Exact field arithmetic gives only two
automorphisms of this quartic field, and both **fix** \(T_2\).
Thus the nontrivial automorphism of its golden quadratic subfield
does not extend to an automorphism of this full Hecke field.
An all-tooth swap at \(251\) would need an enlarged/conjugate packet
or a different operator construction.

For any good inner prime \(q\ne P\), the magic-angle identity
\(\cot\theta_{\rm magic}(q)=q^{-1/2}\) matches the fixed radius
of \(u\mapsto1/(q\bar u)\). Under \(u=q^{-s}\), that radius is
equivalent to \(\operatorname{Re}s=1/2\)
([Lean: circle_iff_re_eq_half](lean_rh_final/RHClose/RuellePencil.lean)).
At \(q=P\), the ramified endpoint is the separate degree-one
root-number operator \(T_P=\varepsilon_P I\) on the golden block.
This exact **local** half-line is distinct from the global RH
statement about zeros of \(\zeta\). The current proof path still
requires the complete photon/golden/complement wave, its metric
window coefficients, and its cofinal Pólya/Weil limit.

### Photon separation by the metric-corrected flow

The existing [RicciClip theorem](lean_rh_final/RiemannHypothesis/RicciClip.lean)
proves at \(P=167\) that the fixed positive generator
\(H=(3I-B_2)D\), \(D=\operatorname{diag}(w_i)\), has the simple
kernel \(\mathbf R\,u\), \(u=D^{-1}\mathbf1\). Its stable discrete
iteration converges to that photon line. The [exact normalization
receipt](sage/_out/366_ricci_hopf_photon_projector_167.json) puts
the same null line in Eichler-normalized coordinates:
\[
 \widetilde H=D^{-1/2}HD^{-1/2},\qquad
 v=D^{1/2}u=D^{-1/2}\mathbf1,\qquad
 \lim_{k\to\infty}(I-\tfrac14\widetilde H)^k
     =P_v=\frac{vv^T}{v^Tv}.
\]
Thus the complementary limit \(I-P_v\) is exactly the horizontal
projector at the photon line. For \(\rho_i=v_i^2\) and
\(m=\sum_i\rho_i\), its covariance numerator is
\[
 C_\rho=m\,\operatorname{diag}(v)(I-P_v)
                \operatorname{diag}(v)
       =m\,\operatorname{diag}(\rho)-\rho\rho^T,
\]
the real [Brandt covariance projector](lean_rh_final/RHClose/BrandtCovarianceProjector.lean).
It annihilates constant profiles. This is the exact finite
flow-to-Hopf-centering identity, with the reciprocal-Eichler metric
included.

The metric change matters: the ordinary Euclidean projector of the
unnormalized flow has entry \((P_u)_{00}=9/481\), while the Hopf/
Eichler projector has \((P_v)_{00}=3/83\). The two have the same
photon line after coordinate normalization but are not the same
matrix. This fixed-generator spectral filter is also distinct from
the nonlinear Ollivier edge-weight flow on the isogeny graph and
from the [Chern–Ricci collapse of elliptic fibers](https://arxiv.org/abs/1302.6545)
on a complex surface. Identifying either geometric flow with this
specific horizontal projector requires an operator-compatible map.

The [all-prime Brandt census](sage/_out/367_all_prime_photon_hopf_flow_census.json)
extends the same fixed-generator mechanism through all 166 prime
levels \(5\le P<1000\), including all eleven strict golden levels.
At every level the \(2\)-isogeny matrix \(B_2(P)\) is nonnegative
with row sum \(3\), is reversible in the Eichler weights, and its
off-diagonal graph is connected. Thus its normalized symmetric form
\(S_P=D^{-1/2}B_2(P)D^{1/2}\) has real spectrum in \([-3,3]\)
and a simple eigenvalue \(3\). The **same** step \(1/4\) therefore
gives, for each checked level,
\[
 \lim_{k\to\infty}\left(I-\tfrac14(3I-S_P)\right)^k
 =P_{\rm photon,P},\qquad
 I-P_{\rm photon,P}=P_{\rm horizontal,P}.
\]
This photon/horizontal split is not peculiar to golden primes. The
golden Galois packet occupies part of the horizontal sector exactly
at the strict golden levels; the complementary cusp sector remains
there too. The standard connectedness of supersingular
\(2\)-isogeny graphs suggests the same algebra for all \(P\ne2\)
([isogeny-graph source](https://www.mathsoc.jp/publication/JMSJ/pdf/JMSJ9162.pdf));
the local receipt is a finite census, not a formal all-level
Brandt-module theorem.

### Which involution the photon flow determines

Let \(\Pi_{\rm ph,P}\) be the metric-corrected flow limit and
\(\Pi_{\rm gold,P}\) the reciprocal-Eichler orthogonal projector
onto \(\ker(T_2^2+T_2-I)\). They give **two commuting involutions**
\[
 J_{\rm flow,P}=2\Pi_{\rm ph,P}-I,\qquad
 J_{\rm gold,P}=I-2\Pi_{\rm gold,P}.
\]
The first is \(+1\) on the photon and \(-1\) on **all** cusp modes;
the second is \(-1\) on the golden packet and \(+1\) on the photon
and complementary cusp. Hence
\(\Pi_{\rm rest,P}=I-\Pi_{\rm ph,P}-\Pi_{\rm gold,P}\) resolves the
three sectors. The golden projector is a spectral projector of
\(T_2\), so \(J_{\rm gold,P}\) commutes with every Hecke \(T_q\).

The [exact eleven-level comparison](sage/_out/368_photon_golden_involution_split.json)
finds that the **actual ramified involution** \(T_P(P)\) equals
\(J_{\rm gold,P}\) on the *full* Brandt module precisely at
\(P=107,167,191,251\) among the scanned strict golden levels.
At \(167\), this gives the particularly clean operator identity
\[
 T_{167}(167)=I-2\Pi_{\rm gold,167},
 \qquad
 \Pi_{\rm ph,167}
 +\Pi_{\rm gold,167}
 +\Pi_{\rm rest,167}=I
 \quad\text{with ranks }1+2+12.
\]
The flow reflection \(J_{\rm flow,P}\) differs from \(T_P(P)\)
at **every** one of the eleven levels: the endpoint does not
flip every cusp mode. At \(23,67,199\) the golden endpoint sign
is \(+1\); at \(383,461,499,677\) the endpoint also flips
additional nongolden cusp modes. Thus the flow determines the
photon reflection, while the \(T_2\) golden projector gives the
uniform all-\(q\) involution; the ramified endpoint realizes that
golden reflection exactly at the four levels just named.

For \(677\), the Brandt-side census is complete. The Kohnen run was
interrupted before an intertwiner certificate, so that level has no
explicit Kohnen comparison here. Even a
finite check at all eleven levels would not prove that strict golden
levels form an infinite or cofinal family. The \(+I\) endpoint levels
use central toric/Gross arithmetic data for the nonzero twist values;
the \(-I\) levels have the signed Heegner-height branch when the
relevant derivatives and Heegner projections are nonzero. A Hecke
intertwiner alone fixes neither branch's arithmetic pairing scale.

### The normalization still to settle at 167

Du's [Theorem 9.3](https://arxiv.org/html/2412.00688) writes the
diagonal Néron–Tate **pairing** of its projected Heegner divisor,
for \(\Delta=1\) and fundamental \(D<0\), with denominator
\(4\pi^2\|G\|_{Pet}^2\). Using the genus-character factorization
\(L_K'(G,1)=L'(G,1)L(G\otimes\chi_D,1)\), this is twice the
number called \(h^{104}_\sigma(D)\) in
[receipt 104](../11_qm_brandt_arithmetic/sage/104_two_place_heights_gross_zagier.sage),
whose denominator is \(8\pi^2\|G\|_{Pet}^2\) after undoing PARI's
level-index normalization. At \(D=-20\), the values would be
\(0.353790899621\ldots\) and \(0.282255389012\ldots\), twice
receipt 104's two values. This is a **comparison of displayed
conventions**, not a contradiction. The factor two at this stage is
accounted for by the Faltings–Hriljac pairing convention:
arithmetic self-intersection is \(-2\widehat h\) for the
**quadratic** canonical height ([arithmetic-surfaces source,
§3.4](https://edoc.hu-berlin.de/server/api/core/bitstreams/f41e338e-04fa-49ee-a65a-990e40290772/content)),
while Du's Theorem 9.1 defines the bilinear Néron–Tate diagonal as
minus that intersection. Hence his diagonal pairing is
\(2\widehat h\) in this convention. This resolves the displayed
\(4\pi^2\) versus \(8\pi^2\) denominator; it does **not** prove
equality of the underlying point/divisor classes or settle the
\(\pm\mu\) count and projection/modular-degree map.
[Receipt 146](../11_qm_brandt_arithmetic/sage/146_af_height_normalisation_consequences.sage)
already flags the projected-Jacobian scale separately from the
reported height. A direct PARI `mfsymbol` attempt on receipt 110's
weight-\(3/2\) form overflowed a 4 GB stack. A serialized retry
with a 6 GB starting stack and 12 GB maximum remained in its first
`mfsymbol` call after prolonged full-CPU work at about 4.6 GB
resident memory; it was stopped with **no Petersson value**.
The [5,000-coefficient Rankin partial-sum probe](sage/_out/361_kohnen_scalar_rankin_estimate.json)
gives only exploratory **scalar** norm estimates near \(0.9\)–\(1.0\)
and \(0.53\)–\(0.57\) at the two embeddings. They have finite-cutoff
error and do not fix the vector-valued norm or \(\kappa\) in (AIPF).

## The genus-two height comparison

There is a published bilinear step beyond an individual height. Kudla,
Rapoport, and Yang identify height-pairing generating series of special
cycles with a derivative of a genus-two weight-\(3/2\) Eisenstein series,
and their arithmetic theta lift has a central \(L'(f,1)\) inner-product
formula ([*Modular Forms and Special Cycles on Shimura Curves*,
Introduction, Theorems 1.0.6–1.0.9](https://www.math.uni-bonn.de/people/rapoport/myalggeom/preprints/kry.pdf)).
For the **modular curve** \(X_0(N)\), Zhu proves the arithmetic
Siegel–Weil identity at arbitrary level:

\[
 \widehat{\deg}\,\widehat\phi_{2,N}
 = \frac{\psi(N)}{24}\,\partial\operatorname{Eis}_{2,N},
 \qquad \psi(N)=N\prod_{p\mid N}(1+p^{-1}).                 \tag{1}
\]

This is [Zhu, Theorem 1.2.3](https://arxiv.org/html/2401.06368).
It retains a **two-index** arithmetic cycle series, including the
archimedean and bad-fiber terms that a scalar height ratio discards.
The first signed pair \((-15,-20)\) has a **concrete incidence** with
Zhu's cycles. At a CM Heegner point \((E,\pi:E\to E')\) of level \(P\),
take an integral CM endomorphism \(\beta\) of trace zero and norm \(m\).
Then \(j=\pi\beta\) satisfies Zhu's defining conditions:

\[
 j\pi^\vee+\pi j^\vee
 =\pi(\beta+\beta^\vee)\pi^\vee=0,
 \qquad j^\vee j=P\,m\,\mathrm{id}_E.
 \tag{1a}
\]

Thus the actual Zhu index is \(t=P m\), not \(|D|\). For
\(P=167\), choose \(\beta_{-15}=\sqrt{-15}\) of norm 15 and
\(\beta_{-20}=\sqrt{-5}\) of norm 5. Their indices are
\(t_{-15}=2505\) and \(t_{-20}=835\), with
\(t_{-15}t_{-20}/167^2=75\) nonsquare. The
[exact arithmetic receipt](sage/_out/358_zhu_heegner_index_167.json)
checks integrality, field discriminants, splitting at 167, both
indices, and the signed multiplier product \(-\varphi\). For the
diagonal restriction of the genus-two series, the relevant
\((t_{-15},t_{-20})\) coefficient sums over its off-diagonal
matrix indices; it is not one isolated Fourier coefficient.

Equation (1a) puts those **points** in Zhu's special cycles. It does
not identify the whole arithmetic divisor \(\widehat Z(t)\) with a
primitive signed Heegner divisor: nonmaximal-order points,
multiplicities, Green terms, and bad-fiber terms must be separated.
Indeed \(\alpha=\pi^\vee j=P\beta\) generates a trace-zero order of
discriminant \(-4Pt\): at these two indices that is
\((-15)(2P)^2\) and \((-20)P^2\), respectively. Thus the
conductor factor is \(2P\) or \(P\), even though the Heegner fields
have fundamental discriminants \(-15\) and \(-20\). This is the
precise primitive-conductor issue in the projection test.
Applying (1)
to the actual signed, golden-projected divisors at level 167 requires
identifying those divisors and their normalization with Zhu's special
cycles. That identification has not been checked here. The definite
quaternion algebra behind the level-167 Brandt module is also not the
indefinite algebra in Kudla–Rapoport–Yang; use Zhu's \(X_0(167)\)
theorem for the modular-curve side rather than silently substituting
the Shimura-curve theorem. More sharply, Kudla–Rapoport–Yang's
Theorem 1.0.9 is stated for newforms with all Atkin–Lehner signs
\(-1\). The level-167 golden form has root number \(-1\), hence
Fricke sign \(+1\) in the thesis convention. Their book points to
**weighted cycles** to remove the sign restriction; those cycles
have not been constructed for this packet here. Zhu's modular-curve
special divisors are themselves \(W_N\)-invariant
([Lemma 7.1.4](https://arxiv.org/html/2401.06368)); this makes the
Fricke-\(+1\) golden projection a concrete compatibility test, not an
automatic identification with the signed Kohnen vector. The distinct
unsigned ternary-order construction in
[receipt 345](sage/345_gross_vector_golden_tower.sage) vanishes on the
measured negative Brandt-endpoint branch at 167, so its failure cannot
be silently transferred to Zhu's different arithmetic cycles.

## The Rankin–Selberg return to a zeta factor

For arithmetic-normalized weight-two coefficients \(a_f(n)\), the good-prime
Hecke recursion gives the exact local identity

\[
 \sum_{k\ge0}a_f(q^k)^2u^k
 =\frac{1+qu}{(1-qu)
       [1-(a_f(q)^2-2q)u+q^2u^2]} .                    \tag{2}
\]

This is the local \(\zeta(s-1)L(\operatorname{Sym}^2f,s)/
\zeta(2s-2)\) factorization, with the bad-prime factor treated
separately; [receipt 338](sage/338_born_rule_rankin_selberg_photon.sage)
checks the measured golden forms at good primes. Rankin's unfolding
also gives, for the **unnormalized** Petersson norm,

\[
 \operatorname*{Res}_{s=2}\sum_{n\ge1}\frac{|a_f(n)|^2}{n^s}
 =\frac{48\pi}{\psi(P)}\langle f,f\rangle_P.        \tag{3}
\]

The normalization and its level index are stated explicitly by
[Zagier, *Modular parametrizations of elliptic curves*, §6](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/E441579F469A627B45A2BD307EDF20B6/S0008439500009073a.pdf/modular-parametrizations-of-elliptic-curves.pdf).
For prime \(P\), \(\psi(P)=P+1\). Consequently the two published
normalizing factors satisfy

\[
 \frac{48\pi}{P+1}\frac{P+1}{24}=2\pi.
 \tag{4}
\]

At \(P=167\) they are \(2\pi/7\) and \(7\); at \(P=23\)
they are \(2\pi\) and \(1\). The cancellation holds at **every**
prime level, so the appearance of \(7\) alone is not a golden-sector
selection rule. Equation (4) shows compatible level-index bookkeeping
if the two pairings are put in the same normalization; it does not
compose the Rankin–Selberg and arithmetic Siegel–Weil kernels, nor
normalize the distinct vector-valued Hodge pairing (DY).

There is an exact guardrail: (2) produces one zeta factor
\(\zeta(s-1)\), whereas the full Brandt photon line has
\(\zeta(s)\zeta(s-1)\) by
[`HeckeLOperator`](lean_rh_final/RHClose/HeckeLOperator.lean).
At \(q=2\), \(a_f(2)^2\) is \(2-\varphi\) or \(\varphi^2\),
while the photon coefficient is \(1+q=3\). The cusp square does not
equal the photon tooth by tooth. Rankin–Selberg supplies a **pole and
Petersson norm**, not the location of the zeros of \(\zeta\).
The [September 11 proof-route test](PROOF_ROUTE_2026-09-11.md)
also rules out treating that pole as an orthogonal positive summand
of the zeta Weil form: the measured Weil form is much smaller than
its pole term and arises from cancellation with prime and archimedean
terms. Its later Rankin–Selberg padding shortcut is explicitly
retracted there.

## The automorphic transfer statement to test

The promising carrier is the **signed, golden-projected arithmetic theta
height kernel**, including the rank-zero/one Eisenstein terms and all
prime-power Hecke actions before squaring. For each Pólya window \(g\),
the same coefficient map must enter both sides of a relative-trace or
theta-unfolding identity:

\[
 \text{full photon + signed Heegner/golden + complementary cusp
 height packet at }P
 \quad\longleftrightarrow\quad
 \text{prime + archimedean + pole terms of the Weil/Pólya form}.
 \tag{5}
\]

Equation (DY) already supplies a vector-valued arithmetic series
with the **actual fundamental-discriminant cosets**, an Eisenstein
degree, and an explicit bad-place/Hodge correction at fixed level.
Equation (1) supplies a sourced genus-two, two-index arithmetic-degree
side; (2)–(3) fix the cusp square and Petersson normalization; the
existing Lean complete-wave Gram retains the cross-prime terms.
The Hecke-equivariant projection of Du–Yang's **generic Jacobian
component** is supplied abstractly by (BO)/Gross–Kohnen–Zagier.
The finite Hecke coordinate map is now explicit in (H167). The
remaining fixed-level work is its **arithmetic coordinate and metric
normalization**: identify receipt 110's chosen scalar Kohnen form
with the precise vector components \((n,\mu)\) above, including their
Fricke combination, and fix the Néron–Tate scale relative to the
reciprocal-Eichler Brandt metric. Then compare the bilinear height
series to the genus-two derivative with Hodge, Green, and bad-fiber
terms retained. The RH-strength step is still the **same-window,
cofinal** transfer to the Weil form.
It must retain the photon separately and use the
current three-color/one-eighth normalization, since the older direct
full-variance trace match has a documented half-gap obstruction.
Neither the published identities nor (4) provide that transfer or RH
on their own.

Zhu's rank split makes the proposed test less vague. The **rank-two**
coefficients are the two-cycle arithmetic intersection terms; the
**rank-one** terms include a special divisor paired with the Hodge
line and a Green-function correction; the **rank-zero** term includes
the Hodge self-pairing and \(\log\det\mathsf y\). Those last two
pieces are concrete places to seek the photon/pole and archimedean
corrections, rather than inserting a positive zeta pole by hand.
The first finite normalization check is now sharply indexed: project
the two Du–Yang arithmetic divisor components
\((n,\mu)=(15/668,\pm73)\) and \((5/167,\pm100)\) onto the
level-167 golden Hecke packet and compare their Néron–Tate cross
pairing with \(-\varphi\) times the \(D=-20\) reference height
(and the Galois-conjugate relation). The abstract ratio is fixed by
(BO)/Gross–Kohnen–Zagier; the uncomputed comparison is its precise
scalar-to-vector and Green/vertical normalization in the active
Brandt coordinates. The scalar Zhu indices \(2505,835\) give
a second, conductor-sensitive comparison. The subsequent cofinal,
same-window limit remains a separate RH-strength question.

One explicit convention check follows immediately. Write the
scalar-to-vector conversion as
\(g_{\rm scalar}(\tau)=\kappa\sum_\mu F_\mu(4N\tau)\),
leaving its exact normalization \(\kappa\) visible. If the
Fricke-paired \(\pm\mu\) components are equal, then
\(c_f(-20)=1\) corresponds to coefficient \(1/(2\kappa)\)
in each \(\mu=\pm100\) component at \(n=5/167\); the
\(\mu=\pm73\) components at \(n=15/668\) are
\(-\varphi/(2\kappa)\). The **ratio** is fixed, while \(\kappa\)
must be determined from the scalar/vector Weil-representation
convention before inserting a Petersson norm into (AIPF).

There is a separate, older arithmetic Siegel–Weil route in
[`14_number_theory/chapter.md`](../14_number_theory/chapter.md)
for the rootless \(O(2,32)\)/Barnes–Wall lift. Its 2026-06-10
correction states that the Gross–Keating to Eisenstein derivative
identity cited from Yuan–Zhang–Zhang is proved at unramified places,
while the required conversion at the ramified place \(167\) is their
Conjecture 5.5.1. Zhu's theorem on \(X_0(N)\) is a different
arithmetic variety and does **not** by itself discharge that older
ramified \(O(2,32)\) claim. The present note follows the later
all-prime-power Brandt/Heegner/Pólya path and keeps these two routes
separate.
