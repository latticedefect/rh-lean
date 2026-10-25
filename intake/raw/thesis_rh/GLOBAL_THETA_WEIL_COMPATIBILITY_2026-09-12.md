# One window through theta, the pole, and the full Weil pairing

12 September 2026. Tom Blackburn's thesis construction; mathematical analysis
prepared with AI assistance. Existing Lean declarations were source-read, not
rebuilt. The domain argument and compatibility theorem below are paper proofs,
not newly Lean-verified declarations. No active Lean file was changed.

**Finding.** The analytic components already join through the same Pólya kernel.
Their cancellation supplies a concrete probe for the current finite construction:
compact cutoffs of the centered Casimir mode have Weil residual tending to zero
but a strictly positive limiting prime-3 jump energy. Consequently the unit-scale
trial weights `16*kappa/q`, the two all-window limits, and literal prime-3 energy
matching cannot all hold together. This rules out that conjunction of supplier
requirements, not the general tooth carrier or RH.

## 1. The existing analytic chain, with its constants

Use the tree's conventions

\[
 \psi(t)=\sum_{n\ge1}e^{-\pi n^2t},\quad
 K(w)=2e^{w/2}\psi(e^{2w}),\quad
 M_g(s)=\int_{\mathbb R}g(w)e^{(s-1/2)w}\,dw.
\]

The actual source identities are

\[
 (\partial_w^2-\tfrac14)K=4\Phi,\qquad
 M_K(s)=\pi^{-s/2}\Gamma(s/2)\zeta(s)\quad(\Re s>1),
 \qquad M_\Phi(s)=\tfrac12\xi(s)\quad(s\in\mathbb C).
 \tag{1}
\]

Sources: `RHClose/PolyaCasimir.lean`, `RHClose/ThetaKernelTransform.lean`, and
`RiemannHypothesis/PolyaTransform.lean:703`. The unregularized K integral must
not be used on the critical line as an ordinary convergent Fourier integral.
The entire transform in the last identity is the one available there.

At s = 0,1 the final identity fixes both pole moments to 1/4. Together with
evenness, it gives the probability measure

\[
 d\nu(w)=4\cosh(w/2)\Phi(w)\,dw,\qquad \nu(\mathbb R)=1.
 \tag{2}
\]

For a smooth real even compact window f, put g = Phi*f. The existing weighted
identity is

\[
 W(g)=D_\infty(f)+\sum_{n\ge2}P_n(f)-\tfrac18\operatorname{Var}_\nu(f),
 \tag{3}
\]

where

\[
 J_f(u)=\int_{\mathbb R}\Phi(w)\Phi(w+u)
                    (f(w+u)-f(w))^2\,dw,
\]
\[
 D_\infty(f)=\int_0^\infty
    \frac{e^{-u/2}}{1-e^{-2u}}J_f(u)\,du,\qquad
 P_n(f)=\frac{\Lambda(n)}{\sqrt n}J_f(\log n).
 \tag{4}
\]

The archimedean expression follows by summing the nonnegative exponential
series in `WeightedWeilIdentity.weightedLevyTerm`; Tonelli applies. Both full
energies are finite on windows by the current energy-limit modules.

The cancellation leading to (3) is already actual mathematics: the compact
ground-state identity retains a mixed Weil term; `PolyaMixedCutoff` proves
that term tends to zero using M_Phi(rho) = 0 at every xi zero. The pole moments
then give exactly the variance correction. No RH is used in this cancellation.

## 2. An independently specified probe: the centered Casimir mode

Define

\[
 g_*(w)=\Phi''(w)-\tfrac14\Phi(w),\qquad
 f_*(w)=\frac{g_*(w)}{\Phi(w)}.
 \tag{5}
\]

Strict positivity and smoothness of Phi make f_* smooth and even. Two
integrations by parts, justified by the theta-series tails, give

\[
 M_{g_*}(s)=\big((s-\tfrac12)^2-\tfrac14\big)M_\Phi(s)
          =\tfrac12s(s-1)\xi(s).
 \tag{6}
\]

Thus one operation annihilates both pole evaluations s = 0,1 and every xi-zero
evaluation. In particular

\[
 \int f_*\,d\nu=4M_{g_*}(0)=0.
 \tag{7}
\]

The zero-side pairing is a sum of real parts of products of Mellin evaluations,
not absolute squares. Equation (6) makes every summand vanish separately; it
does not rely on positivity or on locating zeros on the critical line.

The older `verification/September06NullModeStructureSwing.md` already identifies
the derivative/translate null family and warns against applying compact-window
theorems to noncompact quotients. We retain that warning and supply the cutoff
argument for this particular derivative quotient next. The new application is
to the September 12 tooth weights and their same-map limits.

## 3. Domain proof for this probe

Choose a smooth even chi with 0 <= chi <= 1, chi = 1 on [-1,1] and chi = 0
outside [-2,2]. For R >= 1 set

\[
 f_R(w)=\chi(w/R)f_*(w),\qquad
 g_R(w)=\Phi(w)f_R(w)=\chi(w/R)g_*(w).
 \tag{8}
\]

Each is an admissible window at x_R = exp(4R). The statements below concern
these actual compact windows, followed by R -> infinity.

**Tail estimates.** For w >= 0 the n = 1 term of the defining theta series is

\[
 (2\pi^2e^{9w/2}-3\pi e^{5w/2})e^{-\pi e^{2w}}.
\]

It is positive and bounds Phi from below. Differentiating any fixed number m
of times multiplies each exponential summand by a polynomial in n^2 e^{2w}.
For e^{2w} >= 1 the sum of the remaining polynomial factors times
exp(-pi*(n^2-1)*e^{2w}) is bounded by its convergent polynomial-Gaussian
majorant at 1. Consequently constants c > 0 and C_m exist with

\[
 c e^{9w/2}e^{-\pi e^{2w}}\le\Phi(w),\qquad
 |\Phi^{(m)}(w)|\le C_m e^{(9/2+2m)w}e^{-\pi e^{2w}}.
 \tag{9}
\]

Evenness gives the corresponding absolute derivative bounds at -infinity.
These estimates justify termwise differentiation and the integrations in (6).
They imply

\[
 |f_*(w)|\le C e^{4|w|},\qquad |f_*'(w)|\le C e^{6|w|}.
 \tag{10}
\]

In particular Phi*f_*^2, Phi, and all derivatives of g_* decay faster than
every exponential. Thus f_* is in L2(nu), and dominated convergence gives

\[
 V(f_R)\longrightarrow V(f_*)<\infty.
 \tag{11}
\]

**Energy convergence.** For 0 < u <= 1, the derivative bound in (10), uniform
also for f_R, gives J_(f_R)(u) <= C u^2: use the mean-value integral for the
difference, boundedness of Phi(w+u), and integrability of
Phi(w)*exp(12|w|). The same bound holds for f_*. It is integrable against
the archimedean kernel, which is O(1/u) at zero.

For u >= 1 put h = Phi*f_*^2. Since |f_R| <= |f_*|,

\[
 J_{f_R}(u)\le2\int
       \big[h(w)\Phi(w+u)+\Phi(w)h(w+u)\big]\,dw.
 \tag{12}
\]

For every A > 0 the right side is at most C_A exp(-A u), uniformly in R.
For example, use h(w) <= C exp(-2A|w|), Phi(w+u) <= C exp(-2A|w+u|),
|w|+|w+u| >= u, and integrate the remaining exp(-A|w|) factor.
The second term has the same bound. For each fixed u, dominated convergence
in w identifies the limiting jump integral. Equation (12) then dominates
both the archimedean tail and the prime series, since

\[
 \frac{\Lambda(n)}{\sqrt n}J_{f_R}(\log n)
       \le C_A\frac{\log n}{n^{A+1/2}},\qquad A>1/2.
\]

Therefore

\[
 D(f_R)\to D(f_*)<\infty,\qquad P_3(f_R)\to P_3(f_*).
 \tag{13}
\]

**Weil residual convergence.** On each compact g_R, the existing explicit
formula gives

\[
 W(g_R)=\sum_\rho m_\rho\operatorname{Re}(M_{g_R}(\rho)^2).
 \tag{14}
\]

The exponential-weighted L1 norms of g_R and its first two derivatives are
uniformly bounded by (9), since derivatives of chi(w/R) are uniformly
bounded for R >= 1. Two integrations by parts, using
0 < Re(rho) < 1, give a bound C/(1+|rho|^2) for |M_(g_R)(rho)|, with C
independent of R. For bounded rho use the L1 bound; for large rho use
|rho-1/2| comparable to |rho|. The source theorem
`Hadamard.xiZeros_summable_divisor_inv_sq` supplies the summable majorant
for the squared evaluations, including multiplicities. At each zero,
M_(g_R)(rho) -> M_(g_*)(rho) = 0 by dominated convergence. Applying dominated
convergence to (14) proves

\[
 W(g_R)\longrightarrow0.
 \tag{15}
\]

This proves the diagonal limit for this particular probe; it does not infer a
moving-window diagonal limit from the earlier fixed-second-leg mixed theorem.

## 4. What comes together on this mode

Apply the existing identity (3) to each f_R, then use (11), (13), and (15):

\[
 \boxed{D_\infty(f_*)+\sum_nP_n(f_*)=\tfrac18V(f_*).}
 \tag{16}
\]

All terms are finite. The variance is strictly positive: the n = 1 asymptotic
and its differentiated version give

\[
 f_*(w)\sim4\pi^2e^{4w}\quad(w\to+\infty),
\]

so f_* is nonconstant, while nu has positive density everywhere. Moreover
f_*(w+log 3)-f_*(w) is positive for all sufficiently large w, because its
leading coefficient is (3^4-1)*4*pi^2. Strict positivity of Phi gives

\[
 P_3(f_*)>0. \tag{17}
\]

This is an explicit global cancellation. Even with the pole moment of g_*
zero, the variance correction in weighted coordinates is positive. Removing
the photon moment does not remove that correction.

## 5. Consequence for the current trial tooth weights

In the unit-scale pressure coordinates with tau_(P,q^e) = 16*kappa_(P,q^e)/q,
the exact finite identity from `PRESSURE_SOURCE_STEP_BACK_2026-09-12.md` gives

\[
 E_{P,3}(f)\le3\Delta_P(f),\qquad
 \Delta_P(f)=E_P(f)-N_P(f)/8.
 \tag{18}
\]

Indeed the q = 3 source coefficient in Delta is
1-2*kappa/(3*lambda) >= 1/3. This holds for the tooth n = 3 alone,
regardless of other coordinates.

There is also a proof directly from the existing Lean input, with no chosen
eigenbasis: `PrimeToothSpectralFloors.lower_bound` gives
N_(P,3)/8 = (2/3)*kappa_(P,3)*||u_3||^2 <= (2/3)*E_(P,3).
Every other tooth has nonnegative defect by `eighth_primeToothNormTerm_le`.
Adding proves (18). Thus this test applies to every supported map using that
trial rule, not only a particular implementation of the pressure solve.

Suppose a proposed supplier satisfies, for every compact window f,

\[
 E_P(f)\to D(f),\qquad N_P(f)\to V(f),\qquad
 E_{P,3}(f)\to P_3(f).
 \tag{19}
\]

The last condition is literal prime-3 energy matching; it is stronger than
the total-energy limit and is not a requirement of every current consumer.
For each fixed R, (18)--(19) imply

\[
 P_3(f_R)\le3W(g_R).
\]

Now let R -> infinity. Equations (15) and (17) contradict this inequality.
No interchange of P and R limits is used, and no extension of the arithmetic
maps to noncompact functions is assumed.

**Compatibility theorem.** For the unit-scale trial pressure weights, no
supplier can satisfy all three limits in (19) on every compact window.
The same conclusion holds when each scaled energy is used consistently in
(19) with alpha_P >= 1 and tau unchanged: the tooth contribution obeys
alpha_P*E_(P,3) <= 3*(alpha_P*E_P-N_P/8).

This does not rule out total-energy matching with redistribution between
teeth, different norm weights, or a non-diagonal global norm. Nor does it
rule out a different admissible scale/support choice with alpha_P < 1.
Those cases require their own comparison; (18) must not be transplanted into
them. The original direct-sum architecture remains broader than the
conjunction tested here.

## 6. What this says about a global positive pairing

A genuine representation W(g,h) = <Tg,Th> must reproduce the null cancellation
of the theta/Casimir family on whatever extended domain it claims. A positive
norm of the raw theta input, or separate positive norms of its prime pieces,
does not automatically do that. The existing null-orbit analysis already
states this general constraint; (18)--(19) make it decisive for one specific
September 12 supplier design.

The constructive target is now better specified: derive the full arithmetic
pairing before choosing a diagonal norm rule, and test its prime, archimedean,
and residual contributions together on f_R. If the resulting map mixes places
or produces off-diagonal covariance terms, retain those terms and derive their
signs from the actual construction. Fitting another weight to make the finite
gap automatic would not establish that pairing.

The FLT arithmetic correspondence and Petersson convolution identity remain
useful for constructing that map. They do not yet assert its equality with
the Riemann Weil form. This calculation establishes a compatibility constraint
and an obstruction to one stronger supplier design; it does not prove the
global pairing positive and does not close RH.
