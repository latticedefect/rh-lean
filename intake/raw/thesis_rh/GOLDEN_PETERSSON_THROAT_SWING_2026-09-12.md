# Golden Petersson throat swing: the continuum from the complete arithmetic square

12 September 2026. This note records a new, deliberately narrow proof attempt.
It does not add another finite adapter and it does not postulate an abstract
full-carrier involution. It keeps the packing realization

\[
\mathcal I_P K_{P,n}=T_n(P)\mathcal I_P
\]

as the finite anchor and asks what the **complete squared wave** does when the
golden endpoint \(P\) and the prime-power support \(n\le P\) move together.

The proposed identification is precise enough to fail: the moving-support
Petersson covariance must converge to the archimedean energy minus the golden
photon variance. If it does, positivity of the finite harmonic square gives
the RH-equivalent Pólya gap. If it does not, this route is closed.

**Result of the swing.** The ratio support is indeed dense and the Weyl square
is exact, but the literal Petersson throat limit fails. For every fixed compact
window, the Pólya tooth norms decay super-exponentially in the tooth index.
The classical Petersson--Weil--Bessel majorant then forces the whole moving
covariance to zero. Section 7 gives the calculation. The useful surviving
brick is (4); the same-level Petersson error is not the radial throat.

## 1. The continuum displacement is already inside the cross-prime square

For a prime-power tooth \(n\), put \(a_n=\log n\). The exact common-base to
endpoint conversion already derived in
`GOLDEN_INTERFERENCE_WINDOW_KERNEL_2026-09-12.md:64-129` turns a cross term
between teeth \(m,n\) into an edge whose displacement is

\[
u_{m,n}=a_n-a_m=\log(n/m).
\tag{1}
\]

The conversion also produces fixed compensating base edges. They are part of
the identity and may not be deleted. In centered coordinates the same cross
term gives both half-ratio and half-product legs; the exact four-edge identity
is recorded at `GOLDEN_INTERFERENCE_WINDOW_KERNEL_2026-09-12.md:280-315`.

The apparent mismatch between discrete prime jumps and a continuous radial
variable therefore disappears at the level of support.

**Lemma (two prime-power towers already give dense radial displacements).**
The set

\[
\mathscr R_{2,3}=\{e\log 2-f\log 3:e,f\in\mathbb Z_{\ge1}\}
\]

is dense in \(\mathbb R\).

**Proof.** The number \(\alpha=\log 2/\log 3\) is irrational: a rational
identity \(\alpha=a/b\) would give \(2^b=3^a\). Hence the fractional parts
of \(e\alpha\) are dense modulo one. Given \(r\in\mathbb R\) and
\(\varepsilon>0\), choose arbitrarily large \(e\) for which
\(e\alpha-r/\log3\) lies within \(\varepsilon/\log3\) of an integer \(f\).
Taking \(e\) large makes \(f\ge1\), and then

\[
|e\log2-f\log3-r|<\varepsilon.
\]

Thus the claim holds. \(\square\)

At any finite \(P\) only finitely many such ratios occur. Along a cofinal
sequence of golden endpoints, however, the packing support contains every
\(2^e,3^f\le P\), so its union is dense. This is only a support theorem. It
does **not** say that the arithmetic weights approach the required continuum
measure.

## 2. The \(1/8\) variance is an exact two-branch Weyl square

The established Pólya probability density is

\[
\rho(x)=4\cosh(x/2)\Phi(x),
\]

and the exact edge formula is

\[
\frac18\operatorname{Var}_\nu(f)
=\iint\Phi(x)\Phi(y)\cosh(x/2)\cosh(y/2)
  |f(y)-f(x)|^2\,dx\,dy.
\tag{2}
\]

This is the existing identity at
`GOLDEN_INTERFERENCE_WINDOW_KERNEL_2026-09-12.md:131-166`. It has a useful
factorization that was not isolated there. Define

\[
v(w)=\big(e^{w/4},e^{-w/4}\big)\in\mathbb R^2,
\qquad
\chi(w)=\|v(w)\|^2=e^{w/2}+e^{-w/2}=2\cosh(w/2),
\]

and the two-endpoint edge feature

\[
\mathcal V_f(x,y)
=\frac12\sqrt{\Phi(x)\Phi(y)}[f(y)-f(x)]\,v(x)\otimes v(y).
\tag{3}
\]

Then, exactly,

\[
\|\mathcal V_f(x,y)\|^2
=\Phi(x)\Phi(y)\cosh(x/2)\cosh(y/2)|f(y)-f(x)|^2,
\]

so

\[
\boxed{\frac18\operatorname{Var}_\nu(f)
=\iint\|\mathcal V_f(x,y)\|^2\,dx\,dy.}
\tag{4}
\]

The two components of \(v\) are exchanged by \(w\mapsto-w\). In midpoint
coordinates \(x=t-u/2,\ y=t+u/2\), the same factorization reads

\[
\cosh t+\cosh(u/2)=\frac12\chi(x)\chi(y).
\tag{5}
\]

Thus the variance leg is already a positive square of the two Weyl branches
at the critical exponent. The golden orbit identity supplies its fixed
coefficient \(1/8\); equation (4) specifies the actual window-valued photon
feature that must be extracted from the complete Born square. It is not a
free window isometry and it cannot be fitted separately for each \(f\).

## 3. The full finite quadratic form has exactly the needed slot

Let

\[
S_P=\{n\le P:\Lambda(n)\ne0\},\qquad
\beta_n=\frac{\Lambda(n)}{\sqrt n},
\]

and use the midpoint jump \(D_{\log n}f\) from the existing Pólya energy.
For delta-normalized Hecke columns \(\lambda_\psi(n)\), define the literal
window-valued teeth

\[
q_n(f)=\sqrt{\beta_n}\,D_{\log n}f
\tag{6}
\]

and the level-\(P\) harmonic square

\[
\mathcal B_P(f)
=\sum_\psi\omega_\psi
 \left\|\sum_{n\in S_P}\lambda_\psi(n)q_n(f)\right\|_2^2,
\qquad \omega_\psi\ge0.
\tag{7}
\]

This is nonnegative before any trace formula is used. The already checked
vector-valued Petersson identity
`lean_rh_final/RHClose/GlobalPeterssonLift.lean:53-86` gives

\[
\mathcal B_P(f)
=\sum_{m,n\in S_P}G_P(m,n)
  \langle q_m(f),q_n(f)\rangle,
\qquad
G_P(m,n)=\sum_\psi\omega_\psi\lambda_\psi(m)\lambda_\psi(n).
\tag{8}
\]

Write the Petersson trace as

\[
G_P(m,n)=\delta_{mn}+E_P(m,n).
\tag{9}
\]

The exact Lean decomposition at
`lean_rh_final/RHClose/GlobalPeterssonLift.lean:108-146` then gives

\[
\boxed{\mathcal B_P(f)=\mathcal D_{\mathrm{prime},P}(f)
+\mathcal C_P(f),}
\tag{10}
\]

where

\[
\mathcal D_{\mathrm{prime},P}(f)
=\sum_{n\in S_P}\beta_n\|D_{\log n}f\|_2^2,
\]

\[
\mathcal C_P(f)
=\sum_{m,n\in S_P}E_P(m,n)
  \sqrt{\beta_m\beta_n}
  \langle D_{\log m}f,D_{\log n}f\rangle.
\tag{11}
\]

The conventional normalization of \(\lambda_\psi\) and \(\omega_\psi\)
must be fixed once so that the delta term in (9) is literally one. A change
between raw and unitary Hecke coefficients must be absorbed in (6); it is not
an adjustable scale.

Equation (11), not a single golden packet and not a scalar trace, is the
candidate radial channel. The classical \(E_P\) is the explicit
Kloosterman--Bessel part of the trace formula. Reorganizing every
\(m\ne n\) covariance with the exact endpoint identity produces the dense
ratio edges (1), together with their forced base/product companions. The
oscillation of \(E_P\) is allowed: positivity belongs to the complete square
(7), not to each ratio or Kloosterman summand.

## 4. The one theorem that would close the route

Split the established Pólya energy as

\[
\mathcal D_\Phi=\mathcal D_{\mathrm{arch}}+
\mathcal D_{\mathrm{prime}},
\]

where

\[
\mathcal D_{\mathrm{arch}}(f)
=\int_0^\infty k(u)\|D_uf\|_2^2\,du,
\qquad
k(u)=\frac{e^{-u/2}}{1-e^{-2u}}.
\tag{12}
\]

The exact target is already recorded in common midpoint coordinates at
`GOLDEN_INTERFERENCE_WINDOW_KERNEL_2026-09-12.md:317-348`. The new route
compresses its missing content into the following moving-support assertion.

**Golden Petersson throat limit (candidate, falsified in section 7).** For every compact smooth even
Pólya window \(f\), along a cofinal sequence of golden endpoint levels \(P\),
with support exactly \(S_P\) and with the single delta normalization fixed in
(9),

\[
\boxed{\mathcal C_P(f)\longrightarrow
\mathcal D_{\mathrm{arch}}(f)-\frac18\operatorname{Var}_\nu(f).}
\tag{13}
\]

The diagonal limit is the literal monotone prime-power ledger,

\[
\mathcal D_{\mathrm{prime},P}(f)
\longrightarrow\mathcal D_{\mathrm{prime}}(f).
\tag{14}
\]

Consequently (10), (13), and (14) would give

\[
0\le\lim_P\mathcal B_P(f)
=\mathcal D_\Phi(f)-\frac18\operatorname{Var}_\nu(f).
\tag{15}
\]

The existing Pólya spectral reduction would then imply RH.

This isolates the logical role of each brick:

1. the packing intertwiner says the \(T_n\) quadratic form is the physical
   complete Kerr-cell interference pattern;
2. the golden orbit fixes the photon coefficient \(1/8\);
3. equation (4) identifies the photon as a concrete two-branch edge square;
4. Petersson positivity makes the complementary full cusp square nonnegative;
5. the moving Kloosterman--Bessel covariance must supply the archimedean
   radial ledger and no more.

The radial kernel itself has the exact expansion

\[
k(u)=\sum_{j\ge0}e^{-(2j+1/2)u},\qquad u>0,
\tag{16}
\]

which exposes the half-integer archimedean ladder that (13) must reproduce.
The extremal equal-spin Kerr calculation independently derives a fixed-angle
\(AdS_2\) radial-time throat and its negative curvature
(`../04_substrate/QUEENS_KERR_CELL_DERIVATION_2026-09-12.md:458-501`). That
makes the \(SL_2(\mathbb R)\)/Bessel reading geometrically natural, but it does
not prove (13), nor does it prove that the classical Kerr throat is the
analytic gamma factor.

## 5. Why the old fixed-support Petersson audit does not decide this

For fixed \(m,n\), the Petersson correction \(E_P(m,n)\) tends to zero as the
level grows. That fact recovers the prime diagonal and was previously treated
as the desired estimate. It cannot be applied termwise to (11), because both
indices and the number of covariances grow with \(P\). On the packing support
\(m,n\le P\), the Bessel arguments and the accumulated Kloosterman sums are in
a different, nonuniform regime.

The proposal is therefore **not** that a fixed off-diagonal term survives. It
is that the coupled triangular array

\[
\{E_P(m,n):m,n\in S_P\}
\]

has a distributional limit after contraction with the actual translated
window vectors. Killing this array by an absolute majorant would kill the
only candidate archimedean channel and return the already-falsified
prime-only route.

Nor is any sign required at a fixed ratio. Existing shifted-convolution tests
already show that per-shift positivity fails. Equation (13) concerns the
whole test-function-weighted square, where all ratio, base, and product legs
remain assembled.

## 6. Immediate analytic attack and falsifiers

The next calculation is analytic, not a large finite search:

1. insert the explicit Petersson Kloosterman--\(J_1\) formula for \(E_P\) into
   (11), with \(m,n\) restricted to prime powers at most \(P\);
2. use the exact common-base or centered four-edge identity before estimating;
3. push the resulting ratio-edge distribution against a symbolic compact
   window \(f\), keeping the base/product compensation;
4. apply Voronoi/Kuznetsov or Mellin inversion to the **complete contracted
   sum**, and test whether its transform is exactly (12) minus (4).

The route fails if any one of the following occurs:

- **fixed-support collapse:** an argument silently freezes \(m,n\) before
  taking \(P\to\infty\);
- **wrong kernel:** the contracted Bessel transform is not
  \(k(u)-\cosh t-\cosh(u/2)\) in the midpoint form;
- **wrong frequency growth:** on \(f_k=b\cos(k\cdot)\), the covariance does
  not reproduce the logarithmic archimedean growth;
- **fitted normalization:** the level scale or tooth normalization depends on
  the chosen window;
- **deleted legs:** the ratio terms are retained while the exact base or
  half-product companions are discarded;
- **insufficient carrier:** only the bounded golden pair at one level is used
  instead of the full growing level-\(P\) harmonic/packing sector.

No item above is presently a proof of (13). The real advance is that the
geometric slogan now has one noncircular analytic content: **the throat is the
moving-support Kloosterman--Bessel covariance of the complete squared packing
wave**. That statement can be proved or killed without inventing another
adapter.

## 7. Clean falsifier: the support becomes dense but its Pólya mass does not

The preceding attack can be completed at the level of a majorant; no large
finite calculation is needed.

Let \(f\) be bounded and supported in \([-X,X]\). For \(u>2X\), the integrand
in

\[
J_f(u)=\|D_uf\|_2^2
=\int\Phi(w)\Phi(w+u)|f(w+u)-f(w)|^2\,dw
\tag{17}
\]

is nonzero only if \(w\in[-X,X]\) or \(w+u\in[-X,X]\). In either case one
factor of \(\Phi\) lies in a fixed compact interval and the other is evaluated
at absolute value at least \(u-X\). The kernel is even, and its checked
two-sided envelope gives, on the positive half-line,

\[
0\le\Phi(z)\le B e^{9z/2}e^{-\pi e^{2z}}
\]

(`lean_rh_final/RHClose/PhiAsymptoticObstruction.lean:55-66`; evenness is
`lean_rh_final/RiemannHypothesis/PolyaKernelSchwartz.lean:854-857`). Since the
right-hand envelope is decreasing for all sufficiently large \(z\), there are
constants \(A_f,c_X>0\) such that

\[
J_f(\log n)\le A_f n^{9/2}e^{-c_Xn^2}.
\tag{18}
\]

Therefore, for every fixed polynomial exponent \(A\),

\[
\sum_{n\ge2}n^A\sqrt{\beta_n}\,\|D_{\log n}f\|_2<\infty.
\tag{19}
\]

Now use the exact weight-two Petersson formula

\[
E_P(m,n)=2\pi i^2\sum_{c\equiv0\ (P)}
\frac{S(m,n;c)}cJ_1\!\left(\frac{4\pi\sqrt{mn}}c\right).
\tag{20}
\]

It is Proposition 2.1, equation (2.17), in
[Barrett--Burkhardt--DeWitt--Dorward--Miller](https://arxiv.org/pdf/1604.03224).
The classical bounds

\[
|S(m,n;c)|\le\tau(c)(m,n,c)^{1/2}c^{1/2},
\qquad |J_1(x)|\le x/2
\]

give, for prime \(P\), the coarse but sufficient estimate

\[
\begin{aligned}
|E_P(m,n)|
&\le4\pi^2(mn)^{3/4}
  \sum_{c\equiv0\ (P)}\tau(c)c^{-3/2}\\
&\le8\pi^2\zeta(3/2)^2 P^{-3/2}(mn)^{3/4}.
\end{aligned}
\tag{21}
\]

The second line uses \(c=Pk\),
\(\tau(Pk)\le2\tau(k)\), and
\(\sum_k\tau(k)k^{-3/2}=\zeta(3/2)^2\).

Finally, apply the already formalized covariance majorant
`lean_rh_final/RHClose/GlobalPeterssonLift.lean:148-175` to (11). Equation
(19) with \(A=3/4\) yields the finite constant

\[
M_f=\sum_{n\ge2}n^{3/4}\sqrt{\beta_n}
       \|D_{\log n}f\|_2<\infty,
\]

and hence

\[
\boxed{|\mathcal C_P(f)|
\le8\pi^2\zeta(3/2)^2P^{-3/2}M_f^2
\longrightarrow0.}
\tag{22}
\]

So density of the ratio set is topological but not energetic: the new ratio
edges acquire vanishing mass too rapidly to become the archimedean kernel.
Equation (13) could hold only if
\(\mathcal D_{\mathrm{arch}}(f)=\operatorname{Var}_\nu(f)/8\) for every
window, which is already false. The high-frequency family makes the mismatch
unbounded.

This closes the literal same-level Petersson-covariance swing. Any surviving
global construction must obtain the radial term from a sector whose mass does
not inherit the super-exponential \(D_{\log n}f\) tail--for example, a derived
inter-level/horizon radial operator--while leaving the delta diagonal equal to
the actual prime energy. Renormalizing the teeth to cancel (18) would destroy
that diagonal and is not an admissible repair.
