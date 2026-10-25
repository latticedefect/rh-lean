# Scouting the window lift: variance, energy, and spectral spread

12 September 2026. Tom Blackburn's thesis construction; this analysis was
prepared with AI assistance.

**Finding.** The finite square-root adapter remains valid. A more restrictive
proposal now has a mathematical obstruction: the literal through-level
Brandt carrier, restricted to cuspidal vectors at one level at a time, cannot
match both Pólya variance and Pólya energy on all windows using one scalar
per level. Its relative spectral spread tends to zero. The target energy
is not a scalar multiple of variance.

**Tier and scope.** Sections 1–4 are hand proofs, using the stated classical
Hecke bounds and the prime number theorem for genuine prime-level Brandt
modules. They are not new Lean certificates. The abstract InvolutedHeckeTower
interface does not itself supply those classical cuspidal bounds. Section 5
records a separate interval computation. This does not invalidate the
verified finite adapter or exclude carriers with different geometry.

## 1. First separate norm matching from energy matching

Fix a finite independent centered test family, with covariance matrix
\(V>0\), and let \(D\) be its polarized target energy matrix. For a graph
block with norm matrix \(N>0\) and energy matrix \(K>0\), a matrix of lifted
test columns \(U\) must satisfy
\[
U^\top NU=V,\qquad \alpha U^\top KU=D.
\]
All exact norm matches are parametrized by
\[
U=N^{-1/2}QV^{1/2},\qquad Q^\top Q=I.
\]
Indeed, substitution proves the norm identity. Conversely
\(Q=N^{1/2}UV^{-1/2}\) has orthonormal columns whenever that identity holds.
Therefore the remaining finite energy question is exactly
\[
\boxed{
V^{-1/2}DV^{-1/2}
=Q^\top\bigl(\alpha N^{-1/2}KN^{-1/2}\bigr)Q.}
\tag{1}
\]
This is an isometric compression problem. It tests the same map on both
forms and includes every cross term. Norm matching alone is straightforward
when the block has sufficient dimension; it does not establish (1).

There is a useful finite rejection test before searching for \(Q\).
If the graph's whitened energy has spectrum in \([a,b]\), \(0<a\le b\),
then every isometric compression has spectrum in that interval. For a
positive definite target in (1), necessarily
\[
\frac{\lambda_{\max}(V^{-1/2}DV^{-1/2})}
     {\lambda_{\min}(V^{-1/2}DV^{-1/2})}\le b/a.
\]
The unknown positive scalar \(\alpha\) cancels from this test.

The existing compression machinery is in RHClose/Interlacing.lean, on
RiemannHypothesis/SpectralBridge.lean. The square roots used here are the
same positive square roots underlying GoldenEnergyAdapter.lean. No new
spectral calculus is required.

## 2. The actual through-level carrier becomes nearly scalar on the cusp

Work in the reciprocal Eichler inner product, or in orthonormal coordinates
for that product. At a prime level \(P\), the current carrier is
\[
A_P=\sum_{\substack{q^e\le P\\q\ {\rm prime},\,e\ge1}}
\frac{\log q}{q^{e/2}}\bigl(d_{P,q^e}I-T_{q^e}\bigr),
\qquad
d_{P,n}=
\begin{cases}\sigma_1(n),&n<P,\\1,&n=P.\end{cases}
\]
Define its scalar degree mass and a cuspidal error bound by
\[
c_P=\sum_{q^e\le P}\frac{\log q}{q^{e/2}}d_{P,q^e},
\qquad
r_P=\sum_{q^e<P}(e+1)\log q+\frac{\log P}{\sqrt P}.
\]
For the genuine weight-two cuspidal Hecke action,
\[
\|T_{q^e}\|\le(e+1)q^{e/2}\quad(q^e<P),\qquad
\|T_P\|=1.
\tag{2}
\]
The good-prime estimate follows by expanding the local factor with its two
roots of modulus \(\sqrt q\): the coefficient at \(q^e\) is a sum of
\(e+1\) terms, each of modulus \(q^{e/2}\). The endpoint is the involution.
Self-adjointness makes the eigenvalue bound an operator-norm bound.
The weight-two prime bound is the classical Ramanujan–Petersson theorem;
see Ihara, sections II-2 and IV-1, in
[Ramanujan–Petersson Conjecture](https://www.kurims.kyoto-u.ac.jp/kenkyubu/emeritus/ihara/Ramanujan-PeterssonOriginalFomat.pdf).

The triangle inequality now gives, uniformly on the entire cuspidal space,
\[
\boxed{\|A_P-c_PI\|\le r_P.}
\tag{3}
\]
In particular, this holds on every golden block and after any embedding
whose image lies in the cusp; invariance of that smaller image is unnecessary.

Here is an explicit asymptotic comparison. Put
\(L=\lfloor\log P/\log2\rfloor\) and
\(\theta(x)=\sum_{q\le x}\log q\). Chebyshev's upper bound
\(\theta(x)=O(x)\) gives
\[
r_P\le
2\theta(P)+\sum_{e=2}^{L}(e+1)\theta(P^{1/e})
+\frac{\log P}{\sqrt P}
=O(P)+O(\sqrt P(\log P)^2)=O(P).
\]
Keeping only the unramified primes in \((P/2,P)\) gives
\[
c_P\ge \sqrt{P/2}\,[\theta(P)-\log P-\theta(P/2)].
\]
The unconditional prime number theorem \(\theta(x)\sim x\) makes the
bracket asymptotic to \(P/2\); in particular \(c_P\gg P^{3/2}\).
See [Zagier's proof](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.2307/2975232/fulltext.pdf).
Thus
\[
\boxed{\varepsilon_P:=r_P/c_P=O(P^{-1/2})\longrightarrow0.}
\tag{4}
\]
The ramified degree-one endpoint has been included throughout; replacing it
by the unramified degree would be a different finite operator.

Equations (3)–(4) imply
\[
(1-\varepsilon_P)c_P\|u\|_G^2
\le \langle u,A_Pu\rangle_G
\le(1+\varepsilon_P)c_P\|u\|_G^2.
\tag{5}
\]
The positive cuspidal eigenvalue condition number consequently tends to one.
Increasing the number of cuspidal coordinates does not remove (5).

## 3. What the two limits would force

Suppose \(P_k\to\infty\), \(u_k[f]\) is cuspidal, and the proposed limits hold:
\[
\|u_k[f]\|_G^2\to\mathcal V(f),\qquad
\alpha_k\langle u_k[f],A_{P_k}u_k[f]\rangle_G\to\mathcal E(f),
\quad \alpha_k\ge0.
\tag{6}
\]
Here \(\mathcal E\) is the full Pólya energy: the level-truncated analytic
energy in the interface already converges to it.

Choose one nonconstant window \(f_0\), so \(\mathcal V(f_0)>0\). Divide (5)
by its norm. Its Rayleigh quotient divided by \(c_{P_k}\) tends to one.
Consequently (6) forces
\[
\alpha_kc_{P_k}\to
t:=\mathcal E(f_0)/\mathcal V(f_0)<\infty.
\]
Apply (5) to any other window and use its norm limit:
\[
\boxed{\mathcal E(f)=t\,\mathcal V(f)\quad\hbox{for every window}.}
\tag{7}
\]
For zero variance the upper bound in (5) gives the same conclusion.
This argument needs no choice of a special basis and no rate for the
individual norm limits. The scale being fixed independently of the window
is essential.

In particular, the trial bottom normalization
\(\alpha_P=1/(8\lambda_{\min}(A_{P,g}))\) would force
\(\mathcal E=\mathcal V/8\) on every window. It would make the whole residual
vanish, which is much stronger than the desired nonnegativity.

## 4. The Pólya energy is not scalar variance

This can be shown directly on smooth even compact windows, without using
numerical zeta zeros or assuming RH.

The continuous part of the accepted energy is
\[
\mathcal E_{\rm arch}(f)
=\frac12\iint J(w,v)(f(w)-f(v))^2\,dw\,dv,
\quad
J(w,v)=\Phi(w)\Phi(v)k(|w-v|),
\quad
k(s)=\frac{e^{-s/2}}{1-e^{-2s}}\quad(s>0).
\]
This is the sum of the exponential kernels in PolyaLevyEnergyLimit.lean;
Tonelli applies to its nonnegative integrand. Individual window energies
are finite by that file's summability theorem. Polarization is therefore
legitimate.

Take nonzero, nonnegative, even smooth functions \(f,g\) with disjoint
supports. Their covariance is
\[
\mathcal V(f,g)=
-\left(\int f\,d\nu\right)\left(\int g\,d\nu\right),
\qquad d\nu=4\cosh(w/2)\Phi(w)\,dw.
\]
Polarizing the continuous energy, disjointness gives
\[
\mathcal E_{\rm arch}(f,g)=-\iint J(w,v)f(w)g(v)\,dw\,dv.
\]
Every prime jump contributes a nonpositive cross term as well, since
\((f(w)-f(v))(g(w)-g(v))=-f(w)g(v)-f(v)g(w)\le0\).

Continuity, nonnegativity, and positive total mass of \(\Phi\) give a
positive point \(a>0\) and a neighborhood on which \(\Phi>0\).
For small \(\delta>0\), put the positive-side support of \(f\) inside
\([a,a+\delta]\), that of \(g\) inside
\([a+2\delta,a+3\delta]\), and reflect both evenly. All these functions
fit inside one fixed admissible window. Let \(C\) bound \(\cosh(w/2)\) on
that fixed compact region, and put \(F=\int\Phi f>0\), \(G=\int\Phi g>0\).

On either same-sign support pair, \(0<|w-v|\le3\delta\), so
\[
k(|w-v|)\ge\frac{e^{-3\delta/2}}{6\delta}.
\]
Evenness makes the two same-sign product integrals total \(FG/2\).
Also \(\int f\,d\nu\le4CF\) and \(\int g\,d\nu\le4CG\). Hence
\[
\boxed{
\frac{-\mathcal E(f,g)}
 {(\int f\,d\nu)(\int g\,d\nu)}
\ge \frac{e^{-3\delta/2}}{192C^2\delta}
\longrightarrow+\infty.}
\tag{8}
\]
If (7) held, polarization would make the left side equal to the same finite
constant \(t\) for every such pair. Equation (8) contradicts that.
This proves the stated obstruction for the pure cuspidal, scalar-scaled,
single-level carrier proposal.

## 5. Finite arithmetic check

The companion
[Sage calculation](sage/golden_carrier_spread_2026_09_12.sage)
uses actual Brandt matrices and all actual coefficients
\(\log q/\sqrt{q^e}\) through each tested level. It checks the golden
restriction, invariance, reciprocal-metric symmetry, photon degrees, and
prime-power eigenvalue bounds exactly; it encloses the weighted spectrum
with 128-bit real intervals. These are not the all-one control coefficients
used in the earlier square-root algebra test.

The [receipt](sage/_out/golden_carrier_spread_2026_09_12.json)
records the finite results and source hash. The asymptotic conclusion comes
from (2)–(4), not from extrapolating that finite table.

**927 checks passed.** The two-dimensional golden-block eigenvalue ratios
below are rounded summaries of the recorded interval enclosures:

| Level | Largest / smallest energy eigenvalue | Largest eigenvalue after setting the smallest to 1/8 |
|---|---:|---:|
| 23 | 1.030749 | 0.128844 |
| 67 | 1.034884 | 0.129361 |
| 107 | 1.009946 | 0.126243 |
| 167 | 1.019270 | 0.127409 |
| 383 | 1.002485 | 0.125311 |

The finite sequence need not be monotone. No values from this table are
used to prove the limit. The receipt additionally evaluates the uniform
cuspidal bound at levels 1009, 10007, and 100003.

Sage's initial default direct-subideal run was interrupted while computing
level 167. The completed run uses its documented Brandt-series algorithm,
precomputing through the level for all subsequent Hecke indices. Only the
completed run supplies the receipt above.

## 6. The next useful construction

Equation (1) is a concrete test for any replacement: whiten a fixed window
covariance and compare its entire energy matrix with an isometric
compression of the proposed carrier. A scalar energy fit cannot replace
that test.

The existing positive-profile edge form is the closest prepared alternative:
\[
\mathcal D_{\phi,P}(F)=
\frac12\sum_{n\le P}\frac{\Lambda(n)}{\sqrt n}
\sum_{i,j}G_{ii}(T_n)_{ij}\phi_i\phi_j(F_i-F_j)^2.
\]
Its derivation is already in
[Fricke–Pólya window match, section 4](FRICKE_POLYA_WINDOW_MATCH_2026-09-12.md).
The profile and its sitewise diagonal subtraction change the operator, so
the argument for the raw cuspidal carrier does not automatically apply.
This is not evidence that an arbitrary profile avoids the obstruction:
its normalized spectral spread must itself be checked.
The [completed golden-profile test](GOLDEN_PROFILE_VARIANCE_TEST_2026-09-12.md)
now performs this check for explicit joint-eigenmode profiles. It derives
the exact variance-plus-remainder decomposition and shows that these
profiles still collapse; it also gives a coefficient-growth condition
that a richer proposed profile must confront.
The next substantive test is to specify that profile and vertex map
independently of the test function, then test (1) with its actual norm and
energy. The archimedean contribution and the one-eighth gap still require
their own proofs; the golden identity does not identify the site potential.

Other changes, such as several levels in one carrier or a non-scalar
normalization, also fall outside the theorem above. They need explicit
definitions and a new matching argument. The general EnergyBlock constructor
allows more than golden cuspidal blocks; this note does not prove its full
interface uninhabited.

## Reuse and verification boundary

The searches covered SpherePacking, Mathlib, ClassicalRH, RiemannHypothesis,
PrimeNumberTheoremAnd, RHClose, the older chapter-14 experiments, chapter-13
experiments, and fresh_derivation under Rayleigh, compression, interlacing,
spectral collapse, asymptotically scalar, and condition-number terminology.
The relevant existing reductions are Matrix/Order.lean,
RHClose/Interlacing.lean, WeightedJumpIdentity.lean, PolyaLevyEnergyLimit.lean,
and PolyaProbability.lean. Mathlib/NumberTheory/Chebyshev.lean supplies the
existing theta upper estimate. The saved 094/070b comparison audit and the
336 arithmetic receipt were consulted; their older numerical comparisons
are not substitutes for (1). No new Lean compilation or changes to Sol's
active proof files were made in this scout.
