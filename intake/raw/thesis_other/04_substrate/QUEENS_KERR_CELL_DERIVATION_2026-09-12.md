# Kerr geometry, the eight-dimensional cell, and the reduction that must connect them

**Date:** 2026-09-12. **Scope:** derivations within specified metrics and actions, with exact symbolic checks. These are consequences and tests of Tom Blackburn's substrate proposal; they do not establish its microscopic physical realization.

The principal result is a conditional derivation of four-dimensional Kerr from the vacuum equations inside a specified rotating metric ansatz. A second result derives the instantaneous ergosurface metric of the actual equal-spin eight-dimensional Myers-Perry cell. A third proves that the simplest four-dimensional slice of that cell is not Ricci-flat. Together these identify both a positive construction and a precise requirement on the proposed dimensional reduction.

The calculations use the Queen's papers already read, Chapter 4 §§4.1.2, 4.1.5-4.1.6, 4.1.9 and 4.5.2b, and the actions of receipts 192 and 194. This is a focused derivation, not an audit of the whole thesis. The main chapter is unchanged.

## 1. Inputs, domains, and what was already present

The external metric inputs are:

1. Abdelqader and Lake, *Invariant characterization of the Kerr spacetime*, arXiv:1412.8757v4, especially (8)-(12) and (A.2). [Paper](https://arxiv.org/abs/1412.8757).
2. Pelavas, Neary and Lake, *Properties of the instantaneous Ergo Surface of a Kerr Black Hole*, gr-qc/0012052v2, especially (9), (19), (22) and (24). [Paper](https://arxiv.org/abs/gr-qc/0012052).
3. Myers, *Myers-Perry black holes*, arXiv:1111.1903v1, §1.2.1, equations (1.11)-(1.13). The original PDF metric was checked; the local Markdown extraction omits its equations. [Paper](https://arxiv.org/abs/1111.1903).

Receipt 206 already establishes the complex-profile identity. Receipt 207 checks curvature-gradient contractions and surface geometry, allowing a numerical fallback for some identities. Receipt 208 already supplies an analytic boundary-term proof of the total-curvature integral. None of these is newly discovered here. The present work removes the numerical fallback for the invariant identities, treats the extremal endpoint separately, derives a D8 surface metric, and computes a four-dimensional Ricci tensor with an undetermined radial function.

The corpus search covered `SpherePacking`, the vendored Mathlib, and the sibling `ClassicalRH`, `RiemannHypothesis`, and `PrimeNumberTheoremAnd` trees, using `Gauss-Bonnet`, `Kerr`, `surface of revolution`, `Myers-Perry`, and derivative/integral names. The boundary-term argument uses the fundamental theorem of calculus, represented in `lean_rh_final/.lake/packages/mathlib/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean`, in particular `intervalIntegral.integral_eq_sub_of_hasDerivAt`. That is a library pointer, **not** a claim that these geometric proofs have been encoded in Lean.

Use geometrized units. In 4D, \(m>0\) is the mass length and \(a\ge0\) is the Kerr spin parameter. In D8, \(\mu\) is the metric mass parameter of dimension length to the fifth power; it is not \(m\). Work on regular coordinate patches, excluding \(\Sigma=0\), the rotation axis when using angular coordinates, and zeros of the radial metric denominator. Horizon statements are limits from regular patches. Curvature sign conventions are fixed by the coordinate Riemann formula in the receipt and the usual positive curvature of the round sphere.

## 2. A conditional derivation of the rotating object

**Theorem 1 (vacuum determines the radial profile).** Let \(a\ge0\) be constant, let \(h(r)\) be twice continuously differentiable on a connected positive-radius interval, and set

\[
\Sigma=r^2+a^2\cos^2\theta,\qquad B=r^2+a^2,\qquad \Delta=B-h(r).
\]

Consider the four-dimensional metric

\[
\begin{aligned}
ds^2={}&-\left(1-\frac{h}{\Sigma}\right)dt^2
-\frac{2ah\sin^2\theta}{\Sigma}\,dt\,d\phi
+\frac{\Sigma}{\Delta}dr^2+\Sigma d\theta^2\\
&+\sin^2\theta\left(B+\frac{a^2h\sin^2\theta}{\Sigma}\right)d\phi^2.
\end{aligned}
\]

On a regular open patch, this metric is Ricci-flat if and only if

\[
\boxed{h(r)=2mr}
\]

for a constant \(m\). Positive \(m\) and \(0\le a\le m\), with the usual Kerr extension, give the black-hole family. The vacuum equation alone does not impose these inequalities or extremality.

**Proof.** Write \(c=\cos\theta\), \(v=1-c^2\). Direct evaluation of the Levi-Civita connection and Ricci tensor gives

\[
R=\frac{h''(r)}{\Sigma},\qquad
R_{cc}=\frac{rh'(r)-h(r)}{\Sigma(1-c^2)}.
\]

In particular, \(R_{cc}=0\) implies

\[
\frac{d}{dr}\left(\frac{h(r)}r\right)
=\frac{rh'-h}{r^2}=0.
\]

Connectedness gives \(h/r=C\), so write \(C=2m\). Conversely substitute \(h'=h/r\), \(h''=0\) into the tensor: all ten independent Ricci components vanish. This proves necessity and sufficiency **inside the displayed ansatz**. The receipt derives the components from the metric and its inverse; it does not define a curvature residual to equal the claimed answer. ∎

The asymptotic expansion \(g_{tt}=-1+2m/r+O(r^{-3})\) identifies the conventional mass length. The horizon polynomial is then

\[
\Delta=r^2-2mr+a^2.
\]

A positive double root requires \(r=m\), \(a=m\). Thus the horizon condition and the extremal ratio follow after the metric family is obtained. They are not consequences of the finite Brandt matrix alone.

**What has been derived:** the remaining radial function from a vacuum field equation. **What was specified:** the Kerr angular dependence, the stationary axisymmetric metric form, constant \(a\), and vacuum Einstein dynamics. This is not a uniqueness theorem among all stationary metrics, and it does not derive the angular ansatz from the \(E_8\) projection.

## 3. The Queen's curvature invariants now attach to that metric

For this Kerr solution, put \(z=r+ia\cos\theta\). The complex Weyl contraction is

\[
W_1=I_1+iI_2=\frac{48m^2}{z^6}.
\]

The tensor receipt independently computes the full Riemann contraction and obtains

\[
R_{abcd}R^{abcd}
=\frac{48m^2(r^6-15r^4a^2c^2+15r^2a^4c^4-a^6c^6)}{\Sigma^6}
=\operatorname{Re}W_1.
\]

The imaginary Weyl formula is taken from Abdelqader-Lake with their orientation convention. Reversing orientation changes that pseudoscalar's sign.

Define the dimensionless complex profile

\[
\Psi=\frac{2m}{r+ia\cos\theta}
=\frac{2}{x+iA\cos\theta},\qquad x=r/m,\quad A=a/m.
\]

**Theorem 2.** For every allowed spin, not only extremality,

\[
\boxed{\Psi^6=\frac43m^4 W_1.}
\]

**Proof.** Both sides equal \(64m^6/z^6\). ∎

At \(A=1\), \(x=4\), \(\theta=0\), \(\Psi=(8-2i)/17\). This retains the exact Chapter 4 comparison. Recovering \(\Psi\) *from* \(W_1\) requires a sixth-root branch, a mass normalization, and an orientation convention. It is not an unqualified single-valued invariant globally. A branch continuous from positive real \(\Psi\) at spatial infinity supplies a local exterior convention.

There is also a correction to §4.1.6: a sixth root of \(W_1=48\bar\Psi_2^{\,2}\) is proportional to a **cube root**, not a square root, of the Newman-Penrose Weyl scalar. In the convention \(\bar\Psi_2=-m/z^3\), the exact statement is

\[
\Psi^3=-8m^2\bar\Psi_2.
\]

### Exact invariant detectors and their qualifications

With \(k=-\nabla I_1\), \(l=-\nabla I_2\), let \(I_5=k\cdot k\), \(I_6=l\cdot l\), \(I_7=k\cdot l\). Their contractions require only

\[
g^{rr}=\Delta/\Sigma,\qquad g^{cc}=(1-c^2)/\Sigma.
\]

Substitution into the paper's definitions proves

\[
Q_1=\frac{(r^2-a^2c^2)(r^2-2mr+a^2c^2)}{m\Sigma^{3/2}},\quad
Q_2=\frac{a^2(1-c^2)\Delta}{m^2\Sigma},
\]
\[
Q_3=\frac{r^2-2mr+2a^2-a^2c^2}{2m\sqrt\Sigma}.
\]

All three are checked as rational-function identities after clearing explicitly positive radicals. No random samples replace an equality proof.

The outer ergosurface lies in \(Q_1=0\); the horizon lies in \(Q_2=0\). Additional zeros must be retained: \(Q_2=0\) also on the axis, and \(Q_1=0\) also when \(r^2=a^2c^2\). For \(a=0\), \(Q_2\) vanishes identically. For extremal \(a=m\), \(\Delta=(r-m)^2\), so \(Q_2\) has **no sign change across the horizon**. Chapter 4's general-spin sign-change wording requires this exception.

On the extremal equator,

\[
Q_1=x-2,\qquad Q_2=(1-1/x)^2.
\]

| Geometric landmark | \(x\) | \(Q_1\) | \(Q_2\) |
|---|---:|---:|---:|
| Horizon limit | 1 | -1 | 0 |
| Equatorial static limit | 2 | 0 | 1/4 |
| Retrograde equatorial photon orbit | 4 | 2 | 9/16 |
| Retrograde equatorial ISCO | 9 | 7 | 64/81 |

The orbit labels come from the independent BPT geodesic and stability equations: with \(y=\sqrt{x}>0\), their retrograde conditions factor as \((y-2)(y+1)^2=0\) and \((y-3)(y+1)^3=0\). These yield \(x=4,9\). The invariant values label those orbits; they do not replace their dynamical derivation. Evaluating the *polar* complex profile at \(x=4\) is still a different point from the equatorial photon orbit.

The scalar identities give necessary checks on a candidate Kerr geometry. They are not, on their own, a sufficient characterization of an arbitrary unknown spacetime. In particular, one vanishing syzygy or a single value of the paper's Kerrness function does not supply all vacuum and reconstruction conditions.

## 4. Curvature accounting does not flatten the ergosurface

**Lemma (surface-of-revolution boundary formula).** For a positive metric

\[
ds^2=E(\theta)d\theta^2+G(\theta)d\phi^2,
\qquad \phi\sim\phi+2\pi,
\]

set \(d\rho=\sqrt E\,d\theta\), \(f=\sqrt G\). Then

\[
K=-\frac{f_{\rho\rho}}f,\qquad
\int K\,dA=-2\pi[f_\rho]_{\rm endpoints}.
\]

**Proof.** The metric becomes \(d\rho^2+f(\rho)^2d\phi^2\). Its nonzero connection coefficients are \(\Gamma^\rho_{\phi\phi}=-ff_\rho\) and \(\Gamma^\phi_{\rho\phi}=f_\rho/f\). They give \(K=-f_{\rho\rho}/f\). Since \(dA=f\,d\rho\,d\phi\), integration uses the fundamental theorem of calculus. On an open interval apply this first to compact subintervals, then take the stated endpoint limits. ∎

For the Queen's **Boyer-Lindquist constant-time** ergosurface, put

\[
s_A=\sqrt{1-A^2\cos^2\theta},\quad X=1+s_A,
\quad E=\frac{2m^2X}{s_A^2},\quad
G=2m^2\sin^2\theta(X+A^2\sin^2\theta).
\]

For \(0\le A<1\), the pole slopes are \(f_\rho(0+)=w\), \(f_\rho(\pi-)=-w\), where \(w=\sqrt{1-A^2}\). Consequently

\[
T_S=4\pi w,\qquad \delta_N=\delta_S=2\pi(1-w),\qquad
T_S+\delta_N+\delta_S=4\pi.
\]

This is the analytic proof already present in receipt 208. The last equation is the conical Gauss-Bonnet theorem, with Euler characteristic 2 for the subextremal compact surface with its conical points.

### The extremal endpoint must be treated separately

At \(A=1\), put \(s=\sin\theta>0\). Then

\[
E=2m^2(1+s)/s^2,\qquad G=2m^2s^2(1+s+s^2).
\]

Direct differentiation gives

\[
\boxed{
m^2K=
\frac{20s^5+17s^4+16s^3-14s^2-8s-4}
{8(s^2+s+1)^2}.}
\]

In particular \(K(\pi/2)=3/(8m^2)>0\), whereas the polar limit is \(-1/(2m^2)\). The smooth curvature has both signs. Moreover,

\[
\sqrt E\sim\frac{\sqrt2m}{\theta},\qquad
f\sim\sqrt2m\theta,\qquad f_\rho\sim\theta\to0.
\]

The pole is at logarithmically infinite proper distance. Applying the boundary formula directly on \((\epsilon,\pi-\epsilon)\) and taking \(\epsilon\to0\) gives \(T_S=0\); the integral converges. This proof does not exchange an unproved limit with the integral.

The intrinsic extremal constant-time surface is a cylinder with two infinite cusp ends. Adding two points is a topological compactification, not its metric completion. The limiting subextremal deficits add to \(4\pi\), but they cannot be treated without qualification as two ordinary finite-distance cone vertices of the exactly extremal metric.

Thus the phrase in Chapter 4, “intrinsically flat except at two defects,” is false. The result cannot derive a flat triangular sheet. This concerns the induced slice geometry, not a spacetime curvature singularity at the Kerr rotation poles.

## 5. Deriving the actual D8 equal-spin ergosurface

The following is a direct extension of the method to the specified parent metric. It does not copy the four-dimensional curvature invariant \(W_1\) into eight dimensions.

Set the three Myers-Perry parameters equal to \(a>0\), and write the direction cosines as

\[
\alpha=\cos\theta,\qquad \mu_i=\sin\theta\,n_i,
\qquad\sum_{i=1}^3 n_i^2=1.
\]

Let \(d\Omega_5^2=\sum_i(dn_i^2+n_i^2d\phi_i^2)\) be the round unit \(S^5\) metric and \(\eta=\sum_i n_i^2d\phi_i\) its unit common-phase one-form. Reversing the source's azimuths fixes the sign in \(dt-a\sin^2\theta\eta\). Put

\[
B=r^2+a^2,\quad\Sigma=r^2+a^2\cos^2\theta,
\quad\Delta_8=B^3-\mu r.
\]

The Myers metric becomes

\[
ds_8^2=-dt^2+\frac{\mu r}{B^2\Sigma}(dt-a\sin^2\theta\eta)^2
+\frac{B^2\Sigma}{\Delta_8}dr^2+\Sigma d\theta^2
+B\sin^2\theta d\Omega_5^2.
\]

**Proof of the reduction.** In Myers's notation \(\Pi=B^3\) and \(F=1-a^2\sin^2\theta/B=\Sigma/B\). The direction-cosine constraint gives \(\sum_i n_i\,dn_i=0\); hence the polar coefficient in \(B\sum_i d\mu_i^2+r^2d\alpha^2\) is \(B\cos^2\theta+r^2\sin^2\theta=\Sigma\). All other displayed terms follow by substitution. ∎

The static-limit equation is

\[
\boxed{\mu r=B^2\Sigma,\qquad \Delta_8=a^2B^2\sin^2\theta.}
\]

Let \(r=r_e(\theta)\) be its outer branch. Pull back the metric with \(dt=0\), remembering \(dr=r'_e d\theta\). This gives the **six-dimensional** induced metric

\[
\boxed{
ds_{E,8}^2=E_8d\theta^2+B\sin^2\theta d\Omega_5^2
+a^2\sin^4\theta\eta^2,
\quad E_8=\Sigma\left(1+\frac{(r'_e)^2}{a^2\sin^2\theta}\right).}
\]

Every \(r,B,\Sigma\) in this expression is evaluated on the ergosurface. Dropping the \(r'_e\) term would change the induced geometry. This is the higher-dimensional version of the error the Queen's ergosurface paper warns against.

### Extremal shape and polar asymptotics

The double-root equations give

\[
r_0=a/\sqrt5,\qquad \mu=216\sqrt5\,a^5/125.
\]

Set \(y=r/r_0\). The full outer ergosurface can be specified algebraically:

\[
\boxed{
\sin^2\theta=
\frac{(y^2+5)^3-216y}{5(y^2+5)^2}
=\frac{(y-1)^2(y^4+2y^3+18y^2+34y+125)}{5(y^2+5)^2}.}
\]

The right side is zero at \(y=1\) and strictly increasing for \(y>1\). To verify monotonicity, clear its positive denominator; the derivative numerator factors into (y-1) times a polynomial with nonnegative coefficients and at least one positive coefficient. The unique equatorial endpoint solves

\[
y_e(y_e^2+5)^2=216,
\quad 2<y_e<9/4,
\quad y_e=2.21032007285305415530\ldots.
\]

Its radius is \(r_e(\pi/2)/a=0.98848518698634332430\ldots\). These are algebraic-root evaluations, not fitted orbital radii.

At the north pole the factored equation gives \(y-1=\theta+O(\theta^2)\). Therefore

\[
r_e=r_0+r_0\theta+O(\theta^2),\quad
E_8=\frac{6a^2}{25\theta^2}(1+O(\theta)).
\]

The proper distance again diverges logarithmically:

\[
\rho=\frac{\sqrt6a}{5}\log\theta+O(1).
\]

Holding the \(n_i\) fixed and varying a common phase \(\phi_i=\phi\) gives a two-dimensional meridian/common-phase surface with

\[
G_8=\sin^2\theta(B+a^2\sin^2\theta)
=\frac{6a^2}{5}\theta^2(1+O(\theta)).
\]

Its intrinsic Gaussian curvature tends to

\[
\boxed{K_{\rm meridian}\longrightarrow-\frac{25}{6a^2}.}
\]

This follows from the boundary-coordinate expansion \(f\sim C\exp(\rho/L)\), \(L=\sqrt6a/5\), or by the exact rational curvature formula in the receipt. The algebraic branch has differentiable asymptotic expansions, so differentiating these expansions is legitimate. The south pole is identical by reflection. At the equator this meridional curvature is positive, approximately \(1.59816394/a^2\).

These are intrinsic **two-dimensional** curvature statements inside a six-dimensional surface. They are not the full six-dimensional scalar curvature or Euler density.

### The subextremal D8 cone formula

For outer horizon \(r_+>a/\sqrt5\), set \(x=r_+/a\). Implicit expansion gives

\[
r_e=r_++b\theta^2+O(\theta^4),\qquad
b=\frac{a^2r_+}{5r_+^2-a^2}.
\]

The meridian/common-phase cone slope is

\[
\gamma_8=\frac{1}{\sqrt{1+4b^2/a^2}}
=\frac{5x^2-1}{\sqrt{(5x^2-1)^2+4x^2}}.
\]

Its deficit at each endpoint is \(2\pi(1-\gamma_8)\); the boundary lemma gives integrated Gaussian curvature \(4\pi\gamma_8\) for this two-surface. For the full six-dimensional ergosurface, ordinary two-dimensional Gauss-Bonnet does not apply. Its Euler formula involves the appropriate six-dimensional curvature polynomial and treatment of singular ends.

At extremality, \(\gamma_8\to0\). No nonzero golden curvature split follows just from \(r_0/a=1/\sqrt5\). The golden split at \(A=\varphi^{-1/2}\) in receipt 205 is a distinct **subextremal four-dimensional** spin choice.

## 6. Why the simplest four-dimensional slice does not produce Kerr

**Theorem 3 (failure of the fixed-extra-angle slice).** In the D8 metric of §5, fix \(n=(1,0,0)\), retaining \(t,r,\theta,\phi_1\). Its induced four-dimensional metric has the ansatz of Theorem 1 with

\[
\boxed{h_8(r)=\frac{\mu r}{(r^2+a^2)^2},\qquad
m_{\rm effective}(r)=\frac{\mu}{2(r^2+a^2)^2}.}
\]

For \(\mu>0,r>0\), it is not Ricci-flat on any regular open patch.

**Proof.** The radial coefficient is \(B^2\Sigma/(B^3-\mu r)=\Sigma/(B-h_8)\); the remaining coefficients follow from the common squared one-form. Thus Theorem 1 applies. Since \(h_8/r\) is not constant, it cannot be vacuum Kerr. More explicitly,

\[
\boxed{R^{(4)}=\frac{12\mu r(r^2-a^2)}{\Sigma(r^2+a^2)^4},}
\]
\[
\boxed{R^{(4)}_{cc}=-\frac{4\mu r^3}{\Sigma(1-c^2)(r^2+a^2)^3}\ne0.}
\]

The second identity also excludes the misleading inference from the scalar zero at \(r=a\): the Ricci tensor remains nonzero there. Both formulas are obtained by substitution into the independently computed tensor. ∎

There is no contradiction with the eight-dimensional vacuum equation. Intrinsic curvature of an induced submanifold need not be Ricci-flat when the ambient manifold is Ricci-flat. This is a restriction/slice test, not a Kaluza-Klein reduction, an \(E_8\to H_4\) projection, or a test of every possible quotient and conformal frame.

The result precisely sharpens the orbital-control boundary in Chapter 4. To produce the proposed four-dimensional vacuum exterior, the physical reduction must turn the effective radial profile into (2mr), or change the ansatz and supply the corresponding equations. Simply suppressing the extra angular coordinates does not do so.

## 7. What the existing action can and cannot select

Receipt 192 supplies the metric action

\[
S=\int\sqrt{-g}\left[\frac{R-2\Lambda}{2\kappa}
-\frac12\sum_bK_b(\nabla\Phi^b)^2-W(\Phi)
-\frac14Z(\Phi)F^2\right]+S_{\rm matter}.
\]

Receipt 194 replaces one scalar sector by the perfect square with an independent auxiliary field \(f\):

\[
L_{\rm aux}=-\nabla f\cdot\nabla\sigma
+\lambda f(\nabla\sigma)^2+f^2/2.
\]

**Conditional consequence.** Suppose the constrained scalar potential has a stationary constant configuration \(\Phi_0\), take \(\sigma\) constant, \(f=0\), \(F=0\), and zero matter stress/current. The scalar and gauge equations hold under those hypotheses. The remaining stress is \(T_{\mu\nu}=-W(\Phi_0)g_{\mu\nu}\), so

\[
G_{\mu\nu}+[\Lambda+\kappa W(\Phi_0)]g_{\mu\nu}=0.
\]

If the effective cosmological term vanishes, this is the vacuum equation used in Theorem 1. The existence of such a stationary zero-effective-cosmological configuration is a condition here, not a result of the present calculation.

This produces a conditional family of admissible Kerr exteriors. It leaves \(m\) and \(a\) as integration/boundary data. The same equations permit subextremal Kerr and Schwarzschild. Hence neither the action's stress-conservation identity nor the Queen's reconstruction formula selects an extremal cell or fixes its physical mass scale. A local reconstruction formula measures parameters of an already specified geometry; it does not choose them dynamically.

## 8. Consequences for Chapters 4, 5, and the later physical interpretation

| Link | Established here or already present | Remaining physical step |
|---|---|---|
| Rotating continuum metric | Vacuum forces \(h=2mr\) in the stated 4D ansatz; full Ricci and real Weyl contraction checked | Obtain that ansatz and its boundary data from projected substrate dynamics |
| Complex profile | \(\Psi^6=(4/3)m^4W_1\), with explicit branch/orientation qualifications | Derive the relevant profile from the root/Brandt fields |
| Parent-cell geometry | Explicit six-dimensional D8 ergosurface metric, algebraic shape and polar asymptotics | Derive physical packing, interactions, and a dynamical dimensional reduction |
| Defect curvature | Analytic 4D and meridional D8 boundary formulae | Identify any proposed lattice defects with these geometric defects through a specified map |
| Chapter 5 operator | Existing \(B_2(167)\), its weighted self-adjoint Hamiltonian and finite maps remain available | Relate the operator's field dynamics and normalization to the derived metric |
| Masses and couplings | Existing spectral/closure constructions have not been re-tested or invalidated by this calculation | Match the same physical fields and energy scale to curvature and conserved charges |

The existing static Hecke-equivariant reduction obstruction in §4.5.2b remains relevant. The fixed-angle metric slice tested here is a different construction and has a different failure: a nonzero Ricci tensor. Neither obstruction rules out a dynamical, nonlinear or coarse-grained reduction. Conversely, neither is bypassed by a matching dimension count or a radius relabelling.

The positive derivation is now explicit:

\[
\text{specified rotating 4D metric form}
\; +\;R_{\mu\nu}=0
\quad\Longrightarrow\quad
h=2mr
\quad\Longrightarrow\quad
\text{Kerr curvature, horizon and BPT tests}.
\]

The unproved physical arrow is from the existing substrate/Brandt dynamics to that specified metric form and vacuum exterior. This document neither replaces that arrow by an assumption silently nor claims a proof that it cannot exist.

## 9. What changes in 8D, 6D, 4D, and a specified 2D limit

Here dimension means **spacetime dimension**. A horizon cross-section has two fewer dimensions. These are comparisons at the same positive spin length \(a\), not a claim that mass, angular momentum, or horizon area is conserved between different theories. Their Newton constants \(G_d\) and physical mass normalizations differ.

### Equal-spin extremal solutions in even dimension

Let \(d=2n+2\), \(n\ge1\), with all \(n\) rotation parameters equal to \(a\). The Myers-Perry horizon polynomial is

\[
\Delta_d=(r^2+a^2)^n-\mu r.
\]

At a positive double root \(r_0\), the equations \(\Delta_d=\Delta_d'=0\) give

\[
\mu=\frac{(r_0^2+a^2)^n}{r_0}
=2nr_0(r_0^2+a^2)^{n-1}.
\]

Dividing by the positive factor \((r_0^2+a^2)^{n-1}\) proves

\[
\boxed{r_0=\frac{a}{\sqrt{2n-1}}=\frac{a}{\sqrt{d-3}},\qquad
\Omega_H=\frac{a}{r_0^2+a^2}=\frac{d-3}{(d-2)a}.}
\]

The horizon area is \(\mathcal A_H=\Omega_{2n}(r_0^2+a^2)^n\), where \(\Omega_k\) is the area of the unit round \(S^k\). The section has topology \(S^{2n}\), with a deformed intrinsic metric. The degenerate horizon has zero surface gravity and zero semiclassical Hawking temperature.

| Spacetime | Rotation planes | Horizon topology | \(r_0/a\) | \(a\Omega_H\) | Horizon area |
|---|---:|---|---:|---:|---|
| 8D | 3 | \(S^6\) | \(1/\sqrt5\) | \(5/6\) | \(1152\pi^3 a^6/625\) |
| 6D | 2 | \(S^4\) | \(1/\sqrt3\) | \(3/4\) | \(128\pi^2 a^4/27\) |
| 4D | 1 | \(S^2\) | \(1\) | \(1/2\) | \(8\pi a^2\) |

The equal-spin hypothesis matters. Unequal spins and odd dimensions require their own horizon equations. These formulae cannot be continued to \(d=2\) by substitution.

### A derived two-dimensional radial-time geometry

Write \(q=d-3=2n-1\), \(B=r^2+a^2\), \(\Sigma=r^2+a^2\cos^2\theta\), and \(B_0=r_0^2+a^2\). Complete the square in the common rotating angular direction. The angular quotient's time coefficient is \(-N^2\), with

\[
N^2=-g_{tt}+\frac{g_{t\phi}^2}{g_{\phi\phi}}
=\frac{\Delta_d\Sigma}{B^n\Sigma+\mu r a^2\sin^2\theta},
\qquad
g_{rr}=\frac{B^{n-1}\Sigma}{\Delta_d}.
\]

This quotient retains the effect of rotation in the completed-square angular connection. It is not the induced metric obtained by simply setting \(d\phi=0\). Orthogonal angular directions have no additional time cross-terms in the equal-spin metric.

At extremality define \(D_2=\Delta_d''(r_0)/2=2na^2B_0^{n-2}\), and take

\[
r=r_0+\epsilon R,\qquad
t=\frac{B_0^n}{D_2}\frac{T}{\epsilon},\qquad\epsilon\to0^+.
\]

At each fixed polar angle, the radial-time part tends to

\[
\boxed{ds_2^2=L_d^2(\theta)\left(-R^2dT^2+\frac{dR^2}{R^2}\right),\qquad
L_d^2(\theta)=\frac{a^2[1+(d-3)\cos^2\theta]}{(d-3)^2}.}
\]

**Proof.** Since \(\Delta_d=D_2(r-r_0)^2+O((r-r_0)^3)\), the limiting radial coefficient is \(B_0^{n-1}\Sigma_0/D_2\). On the horizon the denominator of \(N^2\) becomes \(B_0^{n+1}\). The specified time rescaling gives the identical coefficient. Substituting \(r_0^2=a^2/q\) reduces it to the displayed \(L_d^2\). A direct two-dimensional connection and Ricci calculation then gives

\[
\boxed{\mathcal R_2=-\frac{2}{L_d^2(\theta)}
=-\frac{2(d-3)^2}{a^2[1+(d-3)\cos^2\theta]}.}
\]

Thus each fixed-angle base is locally anti-de Sitter in two dimensions, while the full near-horizon solution retains its angular geometry, warp factor, and rotation connection. The exact receipt checks the quotient identity and both limits separately in D4, D6, and D8, and derives the two-dimensional curvature from its metric. ∎

In particular,

\[
\mathcal R_{2\mid8}=-\frac{50}{a^2(1+5\cos^2\theta)},\qquad
\mathcal R_{2\mid4}=-\frac{2}{a^2(1+\cos^2\theta)}.
\]

This is a controlled near-horizon limit of specified classical metrics. It is not a proof of a physical 8D-to-2D collapse.

### A two-dimensional horizon is a different object

The spatial horizon cross-section of extremal **4D** Kerr has

\[
ds_H^2=a^2(1+\cos^2\theta)d\theta^2
+\frac{4a^2\sin^2\theta}{1+\cos^2\theta}d\phi^2,
\]
\[
\boxed{K_H=\frac{2(1-3\cos^2\theta)}{a^2(1+\cos^2\theta)^3},
\qquad\mathcal A_H=8\pi a^2.}
\]

The curvature is \(2/a^2\) at the equator and \(-1/(2a^2)\) at the poles. This smooth compact sphere differs from both the Lorentzian radial-time base above and the constant-time ergosurface with infinite cusp ends in §4. None is a flat sheet.

Finally, in a genuinely two-dimensional spacetime, the algebraic identity \(R_{ab}=\tfrac12 Rg_{ab}\) makes the ordinary Einstein tensor identically zero. Pure 2D Einstein vacuum dynamics therefore do not select a Kerr analogue. A dynamical reduction must supply the extra fields and their equations, such as angular-size scalar fields and a gauge field encoding rotation. No such reduced action is derived by this near-horizon limit alone.

These results compute separate dimensional geometries, a failed simple slice, and a valid near-horizon quotient. A time-dependent dimensional transition still requires a specified dynamical map and its boundary/initial data; the horizon comparison does not supply them.

## 10. Verification and files

Three new receipts run successfully with **70 exact symbolic checks**: 28 geometry/invariant checks, 20 tensor/vacuum checks, and 22 dimension/near-horizon checks. The metric receipt evaluates Christoffel symbols, all independent Ricci components and the full real Riemann-square contraction in a rational function field with independent \(h,h',h''\) jets. The geometry receipt verifies rational identities and exact real-algebraic roots. Decimal values and plotted curves illustrate these results; they are not their proof.

- [Geometry and invariant receipt](sage/queens_kerr_cell_geometry_proofs_2026_09_12.sage)
- [Geometry JSON](sage/_out/queens_kerr_cell_geometry_proofs_2026_09_12.json)
- [Radial vacuum and tensor receipt](sage/queens_kerr_radial_vacuum_derivation_2026_09_12.sage)
- [Tensor JSON](sage/_out/queens_kerr_radial_vacuum_derivation_2026_09_12.json)
- [Dimension and near-horizon receipt](sage/queens_kerr_dimension_limits_2026_09_12.sage)
- [Dimension JSON](sage/_out/queens_kerr_dimension_limits_2026_09_12.json)
- [Scientific figure](sage/_out/queens_kerr_cell_geometry_proofs_2026_09_12.png)
- [Vector figure](sage/_out/queens_kerr_cell_geometry_proofs_2026_09_12.svg)

Run from the repository root:

```sh
DOT_SAGE=/tmp/queens-kerr-sage MPLCONFIGDIR=/tmp/queens-kerr-mpl sage thesis_final/04_substrate/sage/queens_kerr_cell_geometry_proofs_2026_09_12.sage
DOT_SAGE=/tmp/queens-kerr-sage MPLCONFIGDIR=/tmp/queens-kerr-mpl sage thesis_final/04_substrate/sage/queens_kerr_radial_vacuum_derivation_2026_09_12.sage
DOT_SAGE=/tmp/queens-kerr-sage MPLCONFIGDIR=/tmp/queens-kerr-mpl sage thesis_final/04_substrate/sage/queens_kerr_dimension_limits_2026_09_12.sage
```

The JSON files contain source hashes. These are analytic derivations supported by exact computer algebra, **not Lean kernel certifications**. No quantum stability, mass-spectrum validation, full D8 Weyl-invariant reconstruction, or microscopic Kerr-cell formation theorem is asserted.
