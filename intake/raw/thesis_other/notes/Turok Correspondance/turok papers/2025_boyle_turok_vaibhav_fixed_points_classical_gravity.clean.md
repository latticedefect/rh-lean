1.  I
    Introduction
2.  II
    Scale-invariant matter on a classical spacetime
    background
3.  III
    Conformal Wick rotation
4.  IV
    Gravitational Beta Functions
5.  V
    Standard Model Implications
6.  VI
    The Fixed Point Theories
7.  VII
    Discussion
8.  VIII
    Acknowledgements

# Fixed points of classical gravity coupled with a Standard-Model-like theory

Latham Boyle

\Edinburgh

\PI

  
Neil Turok

\Edinburgh

\PI

  
Vatsalya Vaibhav

\Edinburgh

###### Abstract

Coupling quantum field theory (QFT) ​-​ even free QFT ​-​ to gravity leads
to well-known problems. In particular, the stress tensor $T_{\mu\nu}$
(gravity’s source) and its correlators typically diverge in the UV,
creating a conflict between the wildly inhomogeneous spacetime we expect
quantum mechanically and the weakly-curved, macroscopic spacetime we
observe. Are there QFTs for which these divergences cancel? Here, for
simplicity, we consider free quantum fields on a classical curved
background. The aforementioned divergences are related to the running of
the gravitational couplings. We calculate the corresponding beta
functions, identifying a special class of QFTs with UV fixed points at
which $\langle T_{\mu\nu}\rangle$ and all its correlators
$\langle T\ldots T\rangle$ are UV finite. An intriguing example is a
theory like the Standard Model (including right-handed neutrinos) with
$12$ gauge fields, $3$ generations of $16$ Weyl fermions and $36$
four-derivative (Fradkin-Tseytlin) scalars. In the infrared, this theory
has a positive Newton’s constant $G$ and an arbitrarily small
cosmological constant $\Lambda$.

††preprint:
APS/123-QED

## I Introduction

Consider a quantum field theory (QFT) on a classical, curved spacetime
background \[1,
2,
3\]. To renormalize it, local counterterms depending
on the background metric and curvature are required in the Lagrangian.
The coefficients of these “gravitational” terms undergo renormalization
group (RG) flow \[4,
5,
6,
7,
8,
9\] (although we are not quantizing gravity)
 \[1,
2,
3,
10,
11,
12\]. Can this flow have fixed points where the
corresponding gravitational beta functions vanish? If so, what is their
significance?

Recall that in flat spacetime, a QFT is only UV-complete if it flows to
a UV fixed point. If it does not, it can only be a low-energy effective
description. Even if it is
UV-complete, problems arise in coupling it to gravity. Correlators of
the stress tensor $T_{\mu\nu}$, gravity’s source, are typically
afflicted by UV
divergences \[1,
13\], raising a profound puzzle: why is spacetime
apparently so gently curved when the source for gravity diverges so
badly due to short wavelength fluctuations? And does a UV/continuum
limit for spacetime even exist? One possibility is that QFT is only
valid up to a cutoff of order the Planck scale
$m_{Pl}$ \[14\]. Even then, quantum zero-point fluctuations in
the stress tensor would be expected to be $\sim m_{Pl}^{4}$, giving rise
to a wildly curved spacetime at odds with the well-ordered, macroscopic
universe we observe.

In this Letter, we point out an alternative. We identify a special class
of QFTs which possess gravitational fixed points (fixed points at which
all beta functions,
including the
gravitational ones, vanish). As we shall explain (see
Sec. VI), the stress tensor
correlators in these theories are completely free of UV divergences.
Thus, a priori, these QFTs
have a better chance of coupling sensibly to gravity. Furthermore, one
of them is intriguingly close to the Standard Model (SM) of particle
physics.

Previous work \[12\] computed the gravitational $\beta$ functions
due to ordinary quantum matter fields,
i.e., gauge fields, spinor
fields, and 2-derivative scalars. From these results, for the $\beta$
function of the $R^{2}$ coupling to vanish, the matter content must be
restricted to conformally
coupled fields.111Other
indications that conformally coupled fields couple more consistently to
gravity have previously been emphasized
e.g. in Section 2.4 in
\[1\]. But
conventional conformally
coupled fields are insufficient to cancel the other gravitational
$\beta$ functions.

However, a new ingredient changes the story: Fradkin and Tseytlin
\[15,
16\] (and later Paneitz
\[17\]) noticed that there are actually
two ways to conformally
couple a scalar field to gravity in four dimensions: via the
conventional two-derivative (“Klein-Gordon” or “KG”) action
\[18,
19\], or via a four-derivative (“Fradkin-Tseytlin”
or “FT”) action
\[15,
16\]. Here, we extend the calculation of the
gravitational beta functions to include FT scalars. Gravitational fixed
points then exist, but are rare.

In particular, let $n_{1}$, $n_{1/2}$, $n_{0}$ and $n_{0}^{\prime}$
denote the number of gauge fields, Majorana or Weyl spinors, KG scalars
and FT scalars, respectively. As we shall see, canceling the
gravitational beta functions requires $n_{1/2}=4n_{1}$,
$n_{0}^{\prime}=3n_{1}$, and $n_{0}=0$ (no fundamental KG scalars).
Since an FT scalar has twice as many degrees of freedom as a KG scalar
\[20\], such a theory has equal numbers of bosonic and
fermionic degrees of freedom. Furthermore, the ratio of vector, spinor,
and scalar degrees of freedom is $1:4:6$, as in maximal
($\mathcal{N}=4$) flat spacetime supersymmetry.

One such fixed point is particularly intriguing from a phenomenological
standpoint. Consider the SM’s $n_{1}=8+3+1=12$ gauge fields and
$n_{1/2}=3\times 16=48$ Weyl spinors (including right-handed neutrinos).
As previously
noted \[21\], adding $n_{0}^{\prime}=36$ FT scalars (and no
KG scalars, as appropriate if the SM Higgs is composite), cancels the
leading-order vacuum energy and $a$ and $c$ Weyl anomalies. Furthermore,
FT scalars can provide a non-inflationary explanation of the observed
spectrum of primordial density perturbations
\[22\]. The renormalization group (RG) analysis here
is more powerful, allowing us to study the flow of Newton’s constant
$G$.222One
must carefully distinguish different definitions of the running of the
gravitational couplings, which have different meaningins, and
confounding them can lead to confusion. In particular, in this paper we
study the running defined by the Exact Renormalization Group Equation
(ERGE) for the effective action
\[23\] (see
Sec. IV below), and with this
definition the dimensionful gravitational couplings
do run. By contrast, using
a different definition (the running of Lorentzian scattering amplitudes
with respect to external momenta) it has been argued that the
gravitational couplings do
not run
\[24\]. We find $G$ is constant
in the IR, with the correct sign, provided the continuation to Euclidean
signature is performed with due care, in accordance with realistic hot
big bang cosmology.

## II Scale-invariant matter on a classical spacetime background

Consider the Euclidean action $S_{{\rm mat}}$ for a collection of free
fields: $n_{1}$ gauge fields $A_{\mu}$, $n_{1/2}$ Weyl or Majorana
spinor fields $\psi$, $n_{0}$ two-derivative (KG) scalars $\chi$, and
$n_{0}^{\prime}$ four-derivative (FT) scalars $\varphi$, all conformally
coupled to a classical curved spacetime background with metric
$g_{\mu\nu}$ (and tetrad $e_{\mu}^{\,a}$):

$\displaystyle S_{{\rm mat}}$
=
$\displaystyle\int
d^{4}x\sqrt{g}\biggr{[}\frac{1}{4}F_{\mu\nu}F^{\mu\nu}+i\bar{\psi}e^{\mu}_{\,a}\gamma^{a}D_{\mu}\psi$

(1)

+
$\displaystyle\frac{1}{2}\chi(-\Box+\frac{1}{6}R)\chi+\frac{1}{2}\varphi\Delta_{4}\varphi\biggr{]}$

with
$\Delta_{4}\!=\!\Box^{2}+(2R^{\mu\nu}-\frac{2}{3}Rg^{\mu\nu})\nabla_{\mu}\nabla_{\nu}+\frac{1}{3}(\nabla^{\mu}R)\nabla_{\mu}$
(the Fradkin-Tseytlin-Paneitz operator
\[15,
16,
17\]). This action is invariant under the Weyl
symmetry $g_{\mu\nu}\to\Omega^{2}g_{\mu\nu}$,
$e_{\mu}^{\,a}\to\Omega^{1}e_{\mu}^{\,a}$,
$A_{\mu}\to\Omega^{0}A_{\mu}$, $\psi\to\Omega^{-3/2}\psi$,
$\chi\to\Omega^{-1}\chi$, $\varphi\to\Omega^{0}\varphi$.

To $S_{{\rm mat}}$, we add the gravitational action

$\displaystyle S_{{\rm grav}}$
=
$\displaystyle\int
d^{4}x\sqrt{g}\biggr{[}\frac{1}{16\pi G}(R+2\Lambda)$

(2)

$\displaystyle+\lambda_{1}C^{2}+\lambda_{2}E+\lambda_{3}R^{2}+\lambda_{4}\Box
R\biggr{]}\quad$

where $R$ is the Ricci scalar, $\Lambda$ is the cosmological constant,
$C^{2}=R_{\alpha\beta\gamma\delta}^{2}-2R_{\alpha\beta}^{2}+\frac{1}{3}R^{2}$
is the square of the Weyl tensor, and
$E=R_{\alpha\beta\gamma\delta}^{2}-4R_{\alpha\beta}^{2}+R^{2}$ is the
Euler density (or Gauss-Bonnet term).333The
couplings $\lambda_{1},\lambda_{2},\lambda_{3}$ are sometimes denoted
$\lambda_{1}=1/\lambda$, $\lambda_{2}=\theta/\lambda$, and
$\lambda_{3}=-\omega/3\lambda$ in the literature
\[25,
26\]. This local action,
including only terms up to four derivatives, suffices to renormalize the
UV divergences arising from quantizing the matter and to determine all
of the corresponding gravitational $\beta$-functions.

## III Conformal Wick rotation

To renormalize the theory, we analytically continue to Euclidean
spacetime in which the metric has a definite signature. Conventionally,
QFT is studied in maximally symmetric spacetimes (Minkowski, dS or AdS)
where the continuation is obvious. However, the real universe is instead
approximated by an FRW line element
$ds^{2}=a^{2}(\tau)(-d\tau^{2}+d\Omega_{K}^{2})$ where only the
spatial line element
$d\Omega_{K}^{2}$ is maximally symmetric. As shown in
\[27,
28\], the correct continuation depends on the values
of the conserved cosmological parameters. For
realistic values, the
universe expands from a radiation-dominated Big Bang in the past to an
asymptotically de-Sitter boundary in the future. The appropriate Wick
rotation is then
conformal: rotating the
conformal time to imaginary values $\tau\to-i\tau_{E}$ also rotates the
conformal scale factor $a\to-ia_{E}$
\[27\]. (This is most easily seen near the bang, where
the universe is radiation-dominated and $a(\tau)\propto\tau$.) The
difference between an ordinary Wick rotation in flat spacetime and a
conformal one in cosmology is dramatic: the former yields a coefficient
$-1/16\pi G$ in the Euclidean Einstein-Hilbert action whereas the latter
yields $+1/16\pi G$. This is why, for positive $G$, the Einstein-Hilbert
term in
Eq. (2) has a positive
coefficient. 444Note
that either Wick rotation (regular or conformal) yields an Euclidean
Einstein-Hilbert action that is unbounded below
 \[29\]. This poses a well-known difficulty if one
wants to path integrate over $g_{\mu\nu}$; but in this paper we treat
gravity as a classical background and only path integrate over the
matter fields.

## IV Gravitational Beta Functions

The exact renormalization group equation
(ERGE \[23\]) provides an elegant framework for calculating
gravitational beta
functions \[30,
12\]. Instead of the usual effective action
$\Gamma$, obtained by integrating over all field modes, one considers
$\Gamma_{k}$, obtained by only integrating over the high momentum modes
$q\gtrsim k$. It obeys
\[23\]

$$\partial_{t}\Gamma_{k}=\frac{1}{2}{\rm
Tr}\left[\left(\frac{\delta^{2}\Gamma_{k}}{\delta\Phi\delta\Phi}+R_{k}\right)^{-1}\partial_{t}R_{k}\right]$$

(3)

where $\Phi$ stands for all fields over which we are path integrating,
$t={\rm ln}\,k$ and the trace is the formal sum over modes. Each inverse
propagator $z$ is replaced by a modified propagator $P_{k}(z)=z+R_{k}$
that suppresses the propagation of modes with $q\lesssim k$. The
advantage of dealing with the flow of the action with $k$ rather than
the action itself, is that the flow is finite. Furthermore, should the
flow reveal a UV fixed point, it follows that the high frequency modes
cancel out so that the full effective action $\Gamma$ is actually UV
finite.

To evaluate the rhs of
(3) for the theory defined by
$S_{mat}+S_{grav}$, the KG scalar’s inverse propagator
$z_{0}=-\Box+\frac{R}{6}$ is replaced by
$P_{k}^{(0)}(z_{0})=z_{0}+R_{k}(z_{0})$, with
$R_{k}(z)=(k^{2}-z)\Theta(k^{2}-z)$ the “optimized
cut-off” \[31\]. Similarly, for Dirac spinors,
$z_{1/2}=-\Box+\frac{R}{4}$ (the square of the Dirac operator), for
gauge fields $z_{1}=-\Box\delta^{\mu}_{\nu}+R^{\mu}_{\nu}$, and for
ghosts $z_{gh}=-\Box$ (see
e.g.,
\[12\]). Adding the optimized cutoff, we obtain
$P_{k}^{(1/2)}$, $P_{k}^{(1)}$ and $P_{k}^{(gh)}$, respectively. For FT
scalars, $z_{0^{\prime}}=\Delta_{4}$, for which (by dimensions) the
optimized cutoff is $R_{k}(z)=(k^{4}-z)\Theta(k^{4}-z)$ and, as before,
$P_{k}^{(0^{\prime})}$ is their sum.

In this notation, the ERGE
(3) becomes

$\displaystyle\partial_{t}\Gamma_{k}\!=\!\frac{n_{0}}{2}\text{Tr}\frac{\partial_{t}P_{k}^{(0)}(z)}{P_{k}^{(0)}(z)}-\frac{n_{1/2}^{D}}{2}\text{Tr}\frac{\partial_{t}P_{k}^{(1/2)}(z)}{P_{k}^{(1/2)}(z)}\qquad\qquad$

(4)

$\displaystyle\!+\!\frac{n_{1}}{2}\text{Tr}\frac{\partial_{t}P_{k}^{(1)}(z)}{P_{k}^{(1)}(z)}\!-\!n_{1}\text{Tr}\frac{\partial_{t}P_{k}^{(gh)}(z)}{P_{k}^{(gh)}(z)}\!+\!\frac{n^{\prime}_{0}}{2}\text{Tr}\frac{\partial_{t}P_{k}^{(0^{\prime})}\!(z)}{P_{k}^{(0^{\prime})}\!(z)}$

for $n_{0}$ KG scalars, $n^{D}_{1/2}=\frac{1}{2}n_{1/2}$ Dirac spinors
(half the number $n_{1/2}$ of Weyl or Majorana spinors), $n_{1}$ gauge
bosons, and $n_{0}^{\prime}$ FT scalars. The spinor and ghost terms have
minus signs due to fermionic statistics and there are two ghosts per
gauge boson to cancel the two unphysical polarizations.

To evaluate the traces in
Eq. (4), we use heat kernel methods.
If $A$ is a positive elliptic differential operator on a $d$-dimensional
Riemannian manifold, the trace of a function $f(A)$ is given by

$${\rm
Tr}\,f(A)=\sum_{i}f(\lambda_{i})=\int_{0}^{\infty}dt\,K(A,t)\,\tilde{f}(t)$$

(5)

where $\lambda_{i}$ are $A$’s eigenvalues,
$K(A,t)\equiv\sum_{i}{\rm e}^{-t\lambda_{i}}$ is the trace of the heat
kernel of $A$, and
$f(\lambda)=\int_{0}^{\infty}dt{\rm e}^{-\lambda t}\tilde{f}(t)$, with
$\tilde{f}$ its Laplace transform. The heat kernel expansion for a
$p$th-order operator $A$ is
\[32,
33\]

$$K(A,t)=\sum_{m\geq
0}B_{2m}(A)t^{-n}\quad\left(\!n\equiv\frac{d-2m}{p}\right)$$

(6)

with $B_{2m}(A)\!=\!\int d^{d}x\sqrt{g}\,b_{2m}(A)$ the Seeley-DeWitt
coefficients \[32,
33\]. So the trace
(5) becomes

$${\rm Tr}\,f(A)=\sum_{m\geq
0}B_{2m}(A)Q_{n}(f)$$

(7)

where $Q_{n}(f)\equiv\int_{0}^{\infty}dt\,t^{-n}\tilde{f}(t)$. One can
check that

$$Q_{n}(f)=\left\{\begin{array}[]{ll}\frac{1}{\Gamma(n)}\int_{0}^{\infty}dz\,z^{n-1}f(z)&amp;(n&gt;0)\\
(-1)^{n}f^{(|n|)}(0)&amp;(n\leq 0)\end{array}\right.$$

(8)

where $f^{(|n|)}(z)$ is the $|n|$th derivative of $f(z)$.

For $f=\frac{\partial_{t}P_{k}(z)}{P_{k}(z)}$, with
$P_{k}(z)=z+R_{k}(z)$ and $R_{k}(z)=(k^{p}-z)\Theta(k^{p}-z)$ (recall,
$p=2$ for all fields except FT scalars, for which $p=4$), we have
$\partial_{t}P_{k}(z)=pk^{p}\Theta(k^{p}-z)$. It follows that

$$Q_{n}(\frac{\partial_{t}P_{k}}{P_{k}})=\left\{\begin{array}[]{ll}p\,k^{np}/\Gamma(n+1)&amp;\quad(n\geq
0)\\
0&amp;\quad(n&lt;0)\end{array}\right.$$

(9)

so that (with $d=4$),
Eq. (7) becomes

$${\rm
Tr}\frac{\partial_{t}P_{k}(z)}{P_{k}(z)}=\frac{pk^{4}\!B_{0}(z)}{\Gamma\Big{(}\frac{4}{p}\!+\!1\Big{)}}\!+\!\frac{pk^{2}\!B_{2}(z)}{\Gamma\Big{(}\frac{2}{p}\!+\!1\Big{)}}\!+\!pB_{4}(z).$$

(10)

This result gives all terms on the rhs of
(4). The Seeley-Dewitt
coefficients $B_{i}(z)$ for the 2nd-order operators $z_{0}$, $z_{1/2}$,
$z_{1}$ and $z_{gh}$ may be obtained from
\[34,
32\]555In
particular, see Eqs. (4.26-4.28) in
\[32\], which are useful for checking the results in
Table 3 of \[34\] and Table 1 of
\[32\], particularly in the spin 1/2 and spin 1
cases. and the $B_{i}(z)$ for the 4th-order
operator $z_{0}^{\prime}$ from Eqs. (28,29) in
\[33\].

Contributions to the lhs of
(4) arise from the running of the
gravitational effective action:

∂tΓk
$\displaystyle=\int
d^{4}x\sqrt{g}\biggr{[}\frac{1}{16\pi}(\beta_{1/G}R+2\beta_{\Lambda/G})\qquad$

(11)

$\displaystyle\quad+\beta_{1}C^{2}+\beta_{2}E+\beta_{3}R^{2}+\beta_{4}\Box
R\biggr{]},\qquad$

with each beta function the $t$-derivative of the corresponding coupling
in (2). Thus,
Eq. (4) yields

βΛ/G
=
$\displaystyle\frac{k^{4}}{4\pi}\biggr{(}n_{0}-2n_{1/2}+2n_{1}+2n^{\prime}_{0}\biggr{)}$

β1/G
=
$\displaystyle\frac{k^{2}}{6\pi}\biggr{(}n_{1/2}-4n_{1}+n^{\prime}_{0}\biggr{)}$

β1
=
$\displaystyle\frac{\frac{3}{2}n_{0}+\frac{9}{2}n_{1/2}+18n_{1}-12n^{\prime}_{0}}{(4\pi)^{2}180}$

β2
=
$\displaystyle\frac{-\frac{1}{2}n_{0}-\frac{11}{4}n_{1/2}-31n_{1}+14n^{\prime}_{0}}{(4\pi)^{2}180}$

β3
=
0

β4
=
$\displaystyle\frac{n_{0}+3n_{1/2}-18n_{1}+12n^{\prime}_{0}}{(4\pi)^{2}180}\,,$

(12)

whose solutions are straightforwardly obtained:

$\displaystyle\frac{\Lambda(k)}{G(k)}$
=
$\displaystyle\frac{\Lambda(0)}{G(0)}+(n_{0}-2n_{1/2}+2n_{1}+2n_{0}^{\prime})\frac{k^{4}}{16\pi}\,,$

$\displaystyle\frac{1}{G(k)}$
=
$\displaystyle\frac{1}{G(0)}+(n_{1/2}-4n_{1}+n_{0}^{\prime})\frac{k^{2}}{12\pi}\,,$

λi(k)
=
λi(k0) + βiln(k/k0),  i = 1, …, 4

(13)

with $k_{0}$ an arbitrary scale.

## V Standard Model Implications

We have found the running of all terms in the gravitational action by
integrating out conformally coupled free fields: $n_{0}$ KG and
$n_{0^{\prime}}$ FT scalars, $n_{1/2}$ Weyl or Majorana fermions and
$n_{1}$ gauge bosons.

What does this imply for the SM? The SM is, of course, an interacting
QFT. However, when extrapolated to ultra-high energies (up to the Planck
scale and well beyond) SM matter-matter couplings are small and
perturbative \[35\], so a free field approximation is not entirely
unreasonable.

The SM contains $n_{1}=8+3+1=12$ gauge bosons, $n_{0}=4$ real KG
scalars, $n_{0^{\prime}}=0$ FT scalars, and either
$n_{1/2}=3\times 15=45$ or $n_{1/2}=3\times 16=48$ Weyl fermions
(depending on whether or not we include right-handed
neutrinos666RH
neutrinos provide the simplest renormalizable explanation for the
observed neutrino masses and oscillations
\[36\]; and they explain the dark matter
\[37,
38,
39,
40\] and cosmological matter-antimatter asymmetry
\[41,
42\], which are both unexplained in the
RH-neutrinoless SM. ). The first implication of
(IV) is that the vacuum energy
(or cosmological constant) term diverges to minus infinity in the UV.
Heuristically, this would give spacetime a huge negative “tension”
(energy per 3-volume), causing it to be highly negatively curved on
short distances. However, the Lorentzian continuation of a “cosmological
constant” term $\propto k^{4}$, with $k$ the
Euclidean cutoff, is far
from clear. The resulting divergences violate Lorentz
invariance \[43\] and the scale dependence suggests the effective
cosmological constant varies strongly with cosmological epoch, in
conflict with observation. (For an attempt to understand these issues in
de Sitter spacetime, see
Ref. \[44\].) The most straightforward interpretation,
which we explore here, is that such QFT divergences simply must cancel
in order that the matter couples consistently to gravity.

Second, since (if we include right-handed neutrinos) $n_{1/2}=4n_{1}$
and $n_{0^{\prime}}=0$ in the SM, Newton’s constant $G$ does
not run in the UV. This is
bad news because the effective dimensionless coupling in graviton
exchange $\tilde{G}(k)=k^{2}G(k)$ diverges so that perturbative
unitarity is
violated \[45,
14\].777If
we don’t include RH neutrinos, things are even worse: in addition to the
issue in footnote
6, $G$ develops a pole at the
Planck scale, and becomes negative beyond it, again indicating the
theory is sick at high energies. Finally, since
$\lambda_{1}$ and $\lambda_{2}$ are not fixed (and moreover diverge),
the matter stress-tensor correlators $\langle T\ldots T\rangle$ as
inferred from the effective gravitational action, have UV divergences,
as we detail below. For all these reasons, the minimal SM does not seem
to couple consistently to gravity in the UV.

## VI The Fixed Point Theories

In the literature on asymptotic safety,
e.g. \[46,
30\], it is conventional to convert any dimensionful
couplings (in our case $\Lambda$ and $G$) to dimensionless parameters
($\tilde{\Lambda}=k^{-2}\Lambda$ and $\tilde{G}=k^{2}G$), and to study
their running and fixed points. From
(IV), we see that
$\tilde{\Lambda}$ and $\tilde{G}$
do possess UV fixed
points,

Λ̃*
=
$\displaystyle\frac{3(n_{0}-2n_{1/2}+2n_{1}+2n_{0}^{\prime})}{4(n_{1/2}-4n_{1}+n_{0}^{\prime})}$

G̃*
=
$\displaystyle\frac{12\pi}{(n_{1/2}-4n_{1}+n^{\prime}_{0})}\,.$

(14)

Next we can define the rescaled RG parameter:

$$\tilde{k}^{2}=\frac{k^{2}}{\tilde{G}_{*}}=\frac{1}{G(k)},$$

(15)

which should be interpreted as the cut-off measured in units of running
Planck mass \[47,
48\]. The gravitational action
(2) then reads:

$\displaystyle S_{{\rm grav}}$
=
$\displaystyle\int
d^{4}x\sqrt{g}\biggr{[}\frac{\tilde{k}^{2}}{16\pi}(R+2\tilde{k}^{2}\lambda)$

(16)

$\displaystyle+\lambda_{1}C^{2}+\lambda_{2}E+\lambda_{3}R^{2}+\lambda_{4}\Box
R\biggr{]}$

where we have defined the dimensionless coupling
$\lambda=\tilde{\Lambda}\tilde{G}=\Lambda G$. Written in this way, the
action only depends on the four dimensionless couplings
$\lambda,\lambda_{1},\lambda_{2},\lambda_{3}$ (we ignore $\lambda_{4}$
since $\Box R$ is an irrelevant total derivative term), and the explicit
integer powers of $\tilde{k}$ dictated by dimensional analysis (with no
other dimensionful couplings).

Now we observe that the four non-trivial couplings in this theory
($\lambda$, $\lambda_{1}$, $\lambda_{2}$, $\lambda_{3}$) have a
simultaneous fixed point, and the fixed value of $\lambda$ is set to
zero, provided that the matter fields are conformally coupled and the
field content satisfies

n1/2 = 4n1,  n0′ = 3n1,  n0 = 0.

(17)

Note four key points about this condition:

1\.
Eq. (17) (needed to make the beta
functions $\beta_{\Lambda/G}$, $\beta_{1}$, $\beta_{2}$, and $\beta_{3}$
all vanish) also precisely implies that all stress tensor correlators
$\langle T\ldots T\rangle$ are free of UV divergences. This follows from
the fact that the stress tensor is given by the metric variation of the
matter action, i.e., the
action excluding the
Einstein-Hilbert term; and, similarly, the stress tensor
correlators
$\langle T\ldots T\rangle$ are obtained by varying the effective action
$\Gamma$ (again excluding the Einstein-Hilbert term). In particular,
requiring no UV divergence in: $\langle T_{\mu\nu}\rangle$ requires
$\beta_{\Lambda/G}=0$;
$\langle T^{\alpha}_{\alpha}(x)T_{\mu\nu}(y)\rangle$ requires
$\beta_{3}=0$ (Eq. 8.4 in
\[13\]), $\langle T_{\mu\nu}(x)T_{\rho\sigma}(y)$ also
requires $\beta_{1}=0$ (Eqs. 8.8, 8.12 in
\[13\]); and
$\langle T_{\mu\nu}(x)T_{\rho\sigma}(y)T_{\kappa\lambda}(z)\rangle$ also
requires $\beta_{2}=0$ (8.26, 8.34 in
\[13\]). As these restrictions remove all divergences
in the matter effective action,
all correlators
$\langle T\ldots T\rangle$ are free of UV divergences. (Note that the
divergences are
universal - if they cancel
in the vacuum, they cancel in any state.)

2\. This set of free fields leaves us with a) a finite cosmological
constant and Newton’s constant of arbitrary magnitude (set by
observations) in the IR, and b) a scale-invariant theory
(16) at the UV fixed point with
effective gravitational coupling (Newton’s constant $G$) “softening” as
$k^{-2}$ with a break at $k\sim m_{Pl}$ (shown in
Fig. 1).

3\. The coefficient of $R$,
i.e., the inverse of
Newton’s constant, diverges in the UV. However, in situations where the
matter is dominated by a conformal radiation (with a traceless stress
tensor) – e.g. at the Big
Bang – $R$ vanishes by the equations of motion, hence the action remains
finite.

4\. Finally,
Eq. (17) is striking since, in the
standard model ($n_{1}=12$), it requires $n_{1/2}=48$, which is
automatically satisfied by three generations of standard model fermions
(including right-handed neutrinos)! The price of all these cancellations
is twofold: we must
include $3n_{1}=36$ FT scalars, and we
must not include
any fundamental KG
scalars. We discuss these two points in the next section.

Figure 1:
Running of Newton’s gravitational constant G with cut-off scale k, for free fields satisfying (17).

## VII Discussion

In this paper, we have studied free, conformally-coupled quantum matter
fields. We have identified a special class of such theories
(17) exhibiting gravitational UV
fixed points with intriguing and encouraging properties. These fixed
points are certainly interesting from a theoretical standpoint, but
fundamental questions remain about whether/how they might relate to the
real world. Here we point out two key questions, and mention some
related speculations.

Eq.
(17) requires $n_{0}=0$ KG
scalars, and so appears to suggest that the SM Higgs (a KG scalar) is
not a fundamental field. One possibility is that it is instead a
composite field formed from FT scalars and other SM fields. Since
interacting FT scalars are asymptotically free
\[49,
50\], one appealing possibility is that the weak
scale emerges quantum mechanically in the same way that the QCD scale
does, as the scale where an asymptotically free coupling becomes strong.
If this picture can be realized, it offers an appealing solution to the
gauge hierarchy
problem \[51\] (for related ideas, see
\[52\]).

For the standard model (with its $n_{1}=12$ gauge bosons), the fixed
point
(17) also requires
$n_{0}^{\prime}=36$ FT scalars. The Euclidean action for FT scalars,
even interacting, asymptotically free FT scalars of the kind mentioned
above, is positive definite. So there is no problem with including FT
scalars in the Euclidean path integral as we have done here. In fact,
Costello \[53\] and Bittleston et al
\[54\] have argued that such FT scalars
must be included, for
anomaly-cancellation reasons, to make sense of certain interesting
theories in 4D spacetime that are dual to local holomorphic field
theories on twistor
space \[53,
54\]. The question of how to analytically continue
such FT scalar theories to
Lorentzian signature is a
topic of lively debate (see
e.g. \[55,
56,
57,
58,
59,
60,
61,
62,
63,
64,
65,
66,
21,
67,
68,
22,
49,
50\]). These arguments will be reviewed and
addressed in a forthcoming
publication \[51\].

## VIII Acknowledgements

We thank Sam Bateman, Roland Bittleston, John Donoghue, Astrid Eichorn,
Roberto Percacci, Alessia Platania and Roman Zwicky for helpful
discussion. VV is supported by the School of Physics and Astronomy
Studentship at the University of Edinburgh. LB and NT are supported by
STFC Consolidated Grant ‘Particle Physics at the Higgs Centre,’ and NT
is supported by the Higgs Chair at the University of Edinburgh.
Perimeter Institute is supported by the Government of Canada, via
Innovation, Science and Economic Development, Canada and by the Province
of Ontario via the Ministry of Research, Innovation and Science.

## References

- DeWitt
  \[1975\] B. S. DeWitt, Quantum Field
  Theory in Curved
  Space-Time, Phys. Rept. 19, 295 (1975).

- Birrell and Davies
  \[1982\]
  N. D. Birrell and P. C. W. Davies, Quantum Fields in Curved Space, Cambridge
  Monographs on Mathematical Physics (Cambridge University
  Press, Cambridge, UK, 1982).
- Mukhanov and Winitzki
  \[2007\]
  V. Mukhanov and S. Winitzki, *Introduction
  to quantum effects in gravity* (Cambridge University Press, 2007).

- Stueckelberg and Petermann
  \[1953\]
  E. C. G. Stueckelberg and A. Petermann, Normalization
  of constants in the quanta
  theory, Helv. Phys. Acta 26, 499 (1953).

- Gell-Mann and Low
  \[1954\]
  M. Gell-Mann and F. E. Low, Quantum
  electrodynamics at small
  distances, Phys. Rev. 95, 1300 (1954).

- Kadanoff
  \[1966\] L. P. Kadanoff, Scaling
  laws for Ising models near
  T(c), Physics Physique Fizika 2, 263 (1966).

- Callan
  \[1970\] C. G. Callan, Jr., Broken
  scale invariance in scalar field
  theory, Phys. Rev. D 2, 1541 (1970).

- Symanzik
  \[1970\] K. Symanzik, Small distance
  behavior in field theory and power
  counting, Commun. Math. Phys. 18, 227 (1970).

- Wilson and Kogut
  \[1974\]
  K. G. Wilson and J. B. Kogut, The
  Renormalization group and the epsilon
  expansion, Phys. Rept. 12, 75 (1974).

- Wald
  \[1994\] R. M. Wald, *Quantum field
  theory in curved spacetime and black hole thermodynamics* (University
  of Chicago press, 1994).
- Hollands and Wald
  \[2003\]
  S. Hollands and R. M. Wald, On the
  renormalization group in curved
  space-time, Commun. Math. Phys. 237, 123 (2003), arXiv:gr-qc/0209029 .
- Percacci
  \[2006\] R. Percacci, Further
  evidence for a gravitational fixed
  point, Phys. Rev. D 73, 041501 (2006), arXiv:hep-th/0511177 .
- Osborn and Petkou
  \[1994\]
  H. Osborn and A. C. Petkou, Implications of
  conformal invariance in field theories for general
  dimensions, Annals Phys. 231, 311 (1994), arXiv:hep-th/9307010 .
- Caron-Huot and Li
  \[2025\]
  S. Caron-Huot and Y.-Z. Li, Gravity and a
  universal cutoff for field
  theory, JHEP 02, 115, arXiv:2408.06440 [hep-th] .

- Fradkin and Tseytlin
  \[1982a\]
  E. S. Fradkin and A. A. Tseytlin, Asymptotic
  Freedom in Extended Conformal
  Supergravities, Phys. Lett. B 110, 117 (1982a), \[Erratum:
  Phys.Lett.B 126, (1983)\].
- Fradkin and Tseytlin
  \[1982b\]
  E. S. Fradkin and A. A. Tseytlin, One Loop
  Beta Function in Conformal
  Supergravities, Nucl. Phys. B 203, 157 (1982b).

- Paneitz *et al.*
  \[1983\] S. M. Paneitz *et al.*, A
  quartic conformally covariant differential operator for arbitrary
  pseudo-riemannian manifolds (summary), SIGMA. Symmetry, Integrability
  and Geometry: Methods and
  Applications 4, 036 (2008
  (preprint from 1983)).
- Penrose
  \[1964\] R. Penrose, Conformal
  treatment of
  infinity, in Relativity, Groups and Topology, edited
  by C. DeWitt and B. DeWitt (1964) pp. 565–586.
- Callan *et al.*
  \[1970\] C. G. Callan, Jr.,
  S. R. Coleman, and R. Jackiw, A New improved energy - momentum
  tensor, Annals Phys. 59, 42 (1970).

- Fradkin and Tseytlin
  \[1982c\]
  E. S. Fradkin and A. A. Tseytlin, Renormalizable
  asymptotically free quantum theory of
  gravity, Nucl. Phys. B 201, 469 (1982c).

- Boyle and Turok
  \[2021\]
  L. Boyle and N. Turok, Cancelling the
  vacuum energy and Weyl anomaly in the standard model with
  dimension-zero scalar fields
  (2021), arXiv:2110.06258 [hep-th] .

- Turok and Boyle
  \[2023\] N. Turok and L. Boyle, A
  Minimal Explanation of the Primordial Cosmological Perturbations
  (2023), arXiv:2302.00344 [hep-ph] .

- Wetterich
  \[1993\] C. Wetterich, Exact
  evolution equation for the effective potential, Physics Letters
  B 301, 90 (1993).

- Donoghue
  \[2024\] J. F. Donoghue, Do
  $\Lambda_{CC}$ and $G$ run?, in *64th Cracow School of Theoretical
  Physics From the UltraViolet to the InfraRed: A panorama of modern
  gravitational
  physics* (2024) arXiv:2412.08773 [hep-th] .

- Codello and Percacci
  \[2006\]
  A. Codello and R. Percacci, Fixed points of
  higher derivative
  gravity, Phys. Rev. Lett. 97, 221301 (2006), arXiv:hep-th/0607128 .
- de Berredo-Peixoto and Shapiro
  \[2005\]
  G. de Berredo-Peixoto and I. L. Shapiro, Higher
  derivative quantum gravity with Gauss-Bonnet
  term, Phys. Rev. D 71, 064005 (2005), arXiv:hep-th/0412249 .
- Turok and Boyle
  \[2024\]
  N. Turok and L. Boyle, Gravitational
  entropy and the flatness, homogeneity and isotropy
  puzzles, Phys. Lett. B 849, 138443 (2024), arXiv:2201.07279 [hep-th] .

- Boyle and Turok
  \[2024\]
  L. Boyle and N. Turok, Thermodynamic
  solution of the homogeneity, isotropy and flatness puzzles (and a clue
  to the cosmological
  constant), Phys. Lett. B 849, 138442 (2024), arXiv:2210.01142 [gr-qc] .
- Gibbons *et al.*
  \[1978\] G. W. Gibbons,
  S. W. Hawking, and M. J. Perry, Path Integrals and the Indefiniteness
  of the Gravitational
  Action, Nucl. Phys. B 138, 141 (1978).

- Percacci
  \[2017\]
  R. Percacci, An
  Introduction to Covariant Quantum Gravity and Asymptotic Safety, 100
  Years of General Relativity, Vol. 3 (World Scientific, 2017).

- Litim
  \[2001\] D. F. Litim, Optimized
  renormalization group
  flows, Phys. Rev. D 64, 105007 (2001), arXiv:hep-th/0103195 .
- Vassilevich
  \[2003\] D. V. Vassilevich, Heat
  kernel expansion: User’s
  manual, Phys. Rept. 388, 279 (2003), arXiv:hep-th/0306138 .
- Gusynin
  \[1989\] V. P. Gusynin, New
  Algorithm for Computing the Coefficients in the Heat Kernel
  Expansion, Phys. Lett. B 225, 233 (1989).

- Christensen and Duff
  \[1979\]
  S. M. Christensen and M. J. Duff, New
  Gravitational Index Theorems and
  Supertheorems, Nucl. Phys. B 154, 301 (1979).

- Buttazzo *et al.*
  \[2013\] D. Buttazzo, G. Degrassi,
  P. P. Giardino, G. F. Giudice, F. Sala,
  A. Salvio, and A. Strumia, Investigating the near-criticality of the
  Higgs boson, JHEP 12, 089, arXiv:1307.3536 [hep-ph] .
- Navas *et al.*
  \[2024\] S. Navas *et al.* (Particle
  Data Group), Review of particle
  physics, Phys. Rev. D 110, 030001 (2024).

- Canetti *et al.*
  \[2013\] L. Canetti, M. Drewes,
  T. Frossard, and M. Shaposhnikov, Dark Matter, Baryogenesis and
  Neutrino Oscillations from Right Handed
  Neutrinos, Phys. Rev. D 87, 093006 (2013), arXiv:1208.4607 [hep-ph] .
- Boyle *et al.*
  \[2018\] L. Boyle,
  K. Finn, and N. Turok, CPT-Symmetric
  Universe, Phys. Rev. Lett. 121, 251301 (2018), arXiv:1803.08928 [hep-ph] .

- Boyle *et al.*
  \[2022\] L. Boyle,
  K. Finn, and N. Turok, The Big Bang, CPT, and neutrino dark
  matter, Annals Phys. 438, 168767 (2022), arXiv:1803.08930 [hep-ph] .

- Shaposhnikov
  \[2024\] M. Shaposhnikov, Sterile
  neutrinos as dark
  matter, Nucl. Phys. B 1003, 116496 (2024).

- Buchmuller *et al.*
  \[2005\] W. Buchmuller,
  P. Di Bari, and M. Plumacher, Leptogenesis for
  pedestrians, Annals Phys. 315, 305 (2005), arXiv:hep-ph/0401240 .
- Davidson *et al.*
  \[2008\] S. Davidson,
  E. Nardi, and Y. Nir, Leptogenesis, Phys. Rept. 466, 105 (2008), arXiv:0802.2962 [hep-ph] .
- Koksma and Prokopec
  \[2011\]
  J. F. Koksma and T. Prokopec, The
  Cosmological Constant and Lorentz Invariance of the Vacuum State,  
  (2011), arXiv:1105.6296 [gr-qc] .
- Ferrero *et al.*
  \[2025\] R. Ferrero,
  V. Naso, and R. Percacci, Quantum Fields and the Cosmological
  Constant, Universe 11, 173 (2025), arXiv:2503.17203 [hep-th] .

- Han and Willenbrock
  \[2005\]
  T. Han and S. Willenbrock, Scale of quantum
  gravity, Phys. Lett. B 616, 215 (2005), arXiv:hep-ph/0404182 .
- \[46\]
  S. Weinberg, Ultraviolet divergences in
  quantum theories of gravitation, in *General Relativity: An Einstein
  Centenary Survey, ed. S. W. Hawking and W. Israel, isbn =
  ”978-0-521-29928-2”, publisher = ”Cambridge University Press”, address
  = ”Cambridge, UK”, pages=790–831, year=1979*.
- Coleman
  \[1985\]
  S. Coleman, Aspects of Symmetry: Selected Erice
  Lectures (Cambridge University Press, Cambridge, U.K., 1985).

- Codello *et al.*
  \[2013\] A. Codello, G. D’Odorico,
  C. Pagani, and R. Percacci, The Renormalization Group and
  Weyl-invariance, Class. Quant. Grav. 30, 115015 (2013), arXiv:1210.3284 [hep-th] .
- Holdom
  \[2023\] B. Holdom, Running
  couplings and unitarity in a 4-derivative scalar field
  theory, Phys. Lett. B 843, 138023 (2023), arXiv:2303.06723 [hep-th] .

- Holdom
  \[2024\] B. Holdom, UV-complete
  4-derivative scalar field
  theory, Nucl. Phys. B 1000, 116472 (2024), arXiv:2402.09223 [hep-th] .

- \[51\]
  S. Bateman and N. Turok, Asymptotically
  free Abelian Higgs model, in preparation (2025).
- Romatschke *et al.*
  \[2024\] P. Romatschke,
  C.-W. Su, and R. Weller, Mass from Nothing
  (2024), arXiv:2405.00088 [hep-ph] .

- Costello
  \[2021\] K. J. Costello, Quantizing
  local holomorphic field theories on twistor space
  (2021), arXiv:2111.08879 [hep-th] .

- Bittleston *et al.*
  \[2023\] R. Bittleston,
  D. Skinner, and A. Sharma, Quantizing the Non-linear
  Graviton, Commun. Math. Phys. 403, 1543 (2023), arXiv:2208.12701 [hep-th] .

- Lee and Wick
  \[1969\]
  T. D. Lee and G. C. Wick, Negative Metric
  and the Unitarity of the S
  Matrix, Nucl. Phys. B 9, 209 (1969).

- Lee and Wick
  \[1970\]
  T. D. Lee and G. C. Wick, Finite Theory of
  Quantum
  Electrodynamics, Phys. Rev. D 2, 1033 (1970).

- Bogolubov *et al.*
  \[1990\] N. N. Bogolubov,
  A. A. Logunov,
  A. I. Oksak, and I. T. Todorov, eds., General Principles of Quantum Field
  Theory, Mathematical Physics and Applied Mathematics,
  Vol. 10 (Springer, 1990).
- Hawking and Hertog
  \[2002\]
  S. W. Hawking and T. Hertog, Living with
  ghosts, Phys. Rev. D 65, 103515 (2002), arXiv:hep-th/0107088 .
- Rivelles
  \[2003\] V. O. Rivelles, Triviality
  of higher derivative
  theories, Phys. Lett. B 577, 137 (2003), arXiv:hep-th/0304073 .
- Bender and Mannheim
  \[2008\]
  C. M. Bender and P. D. Mannheim, No-ghost
  theorem for the fourth-order derivative Pais-Uhlenbeck oscillator
  model, Phys. Rev. Lett. 100, 110402 (2008), arXiv:0706.0207 [hep-th] .
- Salvio and Strumia
  \[2016\]
  A. Salvio and A. Strumia, Quantum mechanics
  of 4-derivative
  theories, Eur. Phys. J. C 76, 227 (2016), arXiv:1512.01237 [hep-th] .

- Donoghue
  \[2017\] J. F. Donoghue, Quartic
  propagators, negative norms and the physical
  spectrum, Phys. Rev. D 96, 044007 (2017), arXiv:1704.01533 [hep-th] .

- Donoghue and Menezes
  \[2019a\]
  J. F. Donoghue and G. Menezes, Unitarity,
  stability and loops of unstable
  ghosts, Phys. Rev. D 100, 105006 (2019a), arXiv:1908.02416 [hep-th] .

- Donoghue and Menezes
  \[2019b\]
  J. F. Donoghue and G. Menezes, Arrow of
  Causality and Quantum
  Gravity, Phys. Rev. Lett. 123, 171601 (2019b), arXiv:1908.04170 [hep-th] .

- Donoghue and Menezes
  \[2021a\]
  J. F. Donoghue and G. Menezes, Ostrogradsky
  instability can be overcome by quantum
  physics, Phys. Rev. D 104, 045010 (2021a), arXiv:2105.00898 [hep-th] .

- Donoghue and Menezes
  \[2021b\]
  J. F. Donoghue and G. Menezes, Causality
  and gravity, JHEP 11, 010, arXiv:2106.05912 [hep-th] .

- Tseytlin
  \[2023\] A. A. Tseytlin, Comments on
  a 4-derivative scalar theory in 4
  dimensions, Theor. Math. Phys. 217, 1969 (2023), arXiv:2212.10599 [hep-th] .

- Lehners and Stelle
  \[2024\]
  J.-L. Lehners and K. S. Stelle, Higher-order
  gravity, finite action, and a safe beginning for the
  universe, Eur. Phys. J. Plus 139, 380 (2024), arXiv:2312.14048 [hep-th] .

Generated on Thu Sep 11 10:50:08 2025 by
LaTeXML
