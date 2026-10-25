# Golden complete-square swing: put the interference in \(L^2\), not in Petersson error

12 September 2026. This is the surviving redirect after the same-level
Petersson covariance was shown to vanish on every fixed compact Pólya window.
It is a theorem target, not a proof of RH and not a new adapter.

## 1. Start from the assembled Dirac form already in the corpus

The accepted weighted Weil construction has the exact incidence operator

\[
d_{\mathrm W}=d_\infty\oplus d_{\mathbb P},
\qquad
\|d_{\mathrm W}f\|^2=\mathcal D_\Phi(f).
\tag{1}
\]

Its archimedean and prime components are

\[
\|d_\infty f\|^2
=\sum_{j\ge0}\int_0^\infty
e^{-(2j+1/2)u}\|D_uf\|^2\,du,
\tag{2}
\]

\[
\|d_{\mathbb P}f\|^2
=\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}
\|D_{\log n}f\|^2.
\tag{3}
\]

These are the existing definitions and proved summable forms in
`lean_rh_final/RHClose/WeightedWeilIdentity.lean:30-42,95-115`; the assembled
spectral-triple reading is recorded in
`SPECTRAL_TRIPLE_REENTRY_2026-09-12.md:22-80`.

Let \(L=d_{\mathrm W}^*d_{\mathrm W}\) be the positive self-adjoint operator
associated to the closed form, once the operator domain is completed. The
form identity (1) is checked; that completed unbounded-operator packaging is
still open (`SPECTRAL_TRIPLE_REENTRY_2026-09-12.md:75-80`).

### 1.1 The photon target is already a four-channel spinor

The variance side is not an unnamed norm. Put

\[
B_f(t,u)=\sqrt{\Phi(t-u/2)\Phi(t+u/2)}
          [f(t+u/2)-f(t-u/2)]
\]

and define the positive-orientation photon spinor

\[
\mathscr P_f(t,u)=\frac{B_f(t,u)}{\sqrt2}
\left(e^{t/2},e^{-u/4},e^{u/4},e^{-t/2}\right),
\qquad u>0.
\tag{3a}
\]

Its pointwise norm is exactly

\[
\boxed{
\|\mathscr P_f(t,u)\|^2
=\Phi(t-u/2)\Phi(t+u/2)|\Delta_uf(t)|^2
  [\cosh t+\cosh(u/2)].}
\tag{3b}
\]

Therefore the already proved midpoint variance identity becomes

\[
\boxed{
\frac18\operatorname{Var}_\nu(f)
=\int_0^\infty\!\int_{\mathbb R}
  \|\mathscr P_f(t,u)\|^2\,dt\,du.}
\tag{3c}
\]

This four-vector is forced by the two Weyl branches at the two endpoints. If

\[
v(w)=(e^{w/4},e^{-w/4}),\qquad
x=t-u/2,\quad y=t+u/2,
\]

then the components of \(v(x)\otimes v(y)\) are, in order,

\[
e^{t/2},\quad e^{-u/4},\quad e^{u/4},\quad e^{-t/2}.
\tag{3d}
\]

The same-sign endpoint branches are the midpoint/product pair; the
opposite-sign branches are the displacement/ratio pair. Reflection exchanges
the first with the fourth and the second with the third. This is exactly the
channel pattern seen in the centered four-endpoint identity: a pair of shell
moves forces both the half-ratio and half-product legs. What is **not** yet
proved is that the packing coefficients give the amplitudes and measure in
(3a). That coefficient match, rather than another arbitrary window map, is the
remaining bridge.

The algebraic factorization, all four midpoint exponent identities, and the
normalized hyperbolic norm (3b) are Lean-verified in
`lean_rh_final/RHClose/GoldenWeylPhotonSpinor.lean`. The eight declarations
compile with only `propext`, `Classical.choice`, and `Quot.sound`; none uses
`sorryAx`.

There are two different right-hand norms in the equivalent gap formulations,
and they must not be silently identified. Equation (3c) is the photon for the
**direct** inequality

\[
\mathcal D_\Phi(f)\ge \tfrac18\operatorname{Var}_\nu(f).
\]

The complete-square formulation below instead subtracts
\(\mathcal D_\Phi(f)/8=\|d_{\mathrm W}f\|^2/8\) from \(\|Lf\|^2\).
Its photon is therefore edge-valued. The four-channel Weyl spinor is a
channel-shape guide for that construction, but it is not the \(\Gamma/8\)
term unless the packing explicitly realizes the required edge lift. Inserting
an abstract \(L^{1/2}\) to identify the two would merely hide the missing
theorem.

## 2. The complete square is \(\|Lf\|^2\)

The incidence norm (1) is a direct sum, so it contains no interference between
its orthogonal edge labels. The interference appears after the edges are
diverged back to the common vertex/window space. Formally write

\[
L=L_\infty+\sum_{n\ge2}L_n,
\tag{4}
\]

where \(L_n=d_n^*d_n\) includes the fixed coefficient
\(\Lambda(n)/\sqrt n\), and \(L_\infty\) is the half-integer radial sector.
Then the complete squared wave is

\[
\begin{aligned}
\|Lf\|^2
={}&\|L_\infty f\|^2
+2\sum_n\langle L_\infty f,L_nf\rangle\\
&+\sum_{m,n}\langle L_mf,L_nf\rangle.
\end{aligned}
\tag{5}
\]

The last line is the full cross-prime interference pattern. The middle line is
the prime--throat coupling omitted by every prime-only carrier. No Petersson
error is needed to manufacture either set of cross terms, and the
super-exponential tail obstruction does not force (5) to discard the
archimedean sector.

## 3. Exact equivalence with the sharp gap

On the mean-zero window space, the RH-equivalent Pólya inequality is

\[
\langle f,Lf\rangle_\nu
\ge\frac18\|f\|_\nu^2.
\tag{6}
\]

For a nonnegative self-adjoint \(L\) whose kernel is the constants, the
spectral theorem gives the exact equivalence

\[
\boxed{
L\ge\frac18I\text{ on }1^\perp
\quad\Longleftrightarrow\quad
L^2-\frac18L\ge0.}
\tag{7}
\]

Indeed, both statements say that the nonzero spectrum of \(L\) is contained in
\([1/8,\infty)\). In quadratic-form language, the right side is

\[
\boxed{
\|Lf\|_\nu^2-\frac18\|d_{\mathrm W}f\|^2\ge0.}
\tag{8}
\]

This is not progress by itself: (8) is equivalent to the sharp gap. Its value
is that it types the user's proposed mechanism literally. The first term is
the complete wave squared, including all cross-prime and prime--throat
interference; the second is the golden \(1/8\) photon payment. A proof must
derive a nonnegative factorization of their difference from the packing
involution.

## 4. Carré-du-champ form

Put \(\mathscr L=-L\), so \(\mathscr L\) has the Markov-generator sign, and
define

\[
\Gamma(f,g)=\frac12\big[\mathscr L(fg)
-f\mathscr Lg-g\mathscr Lf\big],
\]

\[
\Gamma_2(f)=\frac12\mathscr L\Gamma(f,f)
-\Gamma(f,\mathscr Lf).
\tag{9}
\]

For an invariant reversible probability measure \(\nu\), integration gives

\[
\int\Gamma(f,f)\,d\nu=\langle f,Lf\rangle_\nu,
\qquad
\int\Gamma_2(f)\,d\nu=\|Lf\|_\nu^2.
\tag{10}
\]

Thus (8) is exactly the **integrated** curvature inequality

\[
\boxed{
\int\left[\Gamma_2(f)-\frac18\Gamma(f,f)\right]d\nu\ge0.}
\tag{11}
\]

No pointwise lower bound on \(\Gamma_2\) is required. That distinction matters:
the previously falsified pointwise kernel comparisons do not decide (11).
For a jump generator, expanding \(\Gamma_2\) creates squared mixed second
differences

\[
f(x+a+b)-f(x+a)-f(x+b)+f(x),
\tag{12}
\]

indexed by pairs of jumps. Equation (12) is the analytic parallelogram made by
two shell moves. It is the natural home for the \(Q\)-to-\(P\) packing
interference; variable ground-state rates add further curvature terms whose
sign must be retained rather than assumed.

### 4.1 The actual reversible generator, without an unnamed map

This generator can be written directly from the existing weighted jumps. For
a positive discrete shift \(a\) with coefficient \(c_a\), put

\[
j_a(x)=c_a\Phi(x)\Phi(x+a),
\qquad \rho(x)=4\cosh(x/2)\Phi(x).
\]

The positive generator associated to that unoriented edge is

\[
(L_af)(x)=\frac1{\rho(x)}\left\{
j_a(x)[f(x)-f(x+a)]
+j_a(x-a)[f(x)-f(x-a)]\right\}.
\tag{13}
\]

Detailed balance is literal because
\(j_a(x)=j_{-a}(x+a)\). A change of variables gives

\[
\langle f,L_af\rangle_\nu
=c_a\int\Phi(x)\Phi(x+a)|f(x+a)-f(x)|^2dx.
\tag{14}
\]

For prime teeth take \(a=\log n\) and
\(c_a=\Lambda(n)/\sqrt n\). For the archimedean sector integrate (13) over
\(a=u>0\) with density \(k(u)\). Hence the full positive generator is fixed by
the already proved Pólya form; no window-to-graph isometry has been inserted.

For any finite formal truncation \(A\) of these shifts, define

\[
F_A(x)=\sum_{a\in A}\left{
j_a(x)[f(x)-f(x+a)]
+j_a(x-a)[f(x)-f(x-a)]\right\}.
\]

Then the complete square is exactly

\[
\boxed{\|L_Af\|_\nu^2=\int_{\mathbb R}\frac{|F_A(x)|^2}{\rho(x)}dx.}
\tag{15}
\]

Expanding (15) produces every signed pair
\((+a,+b),(+a,-b),(-a,+b),(-a,-b)\). The elementary endpoint identity converts
these into the forced ratio and product displacements \(|a-b|\) and \(a+b\).
Reflection \(x\mapsto-x\) exchanges the two orientations because both
\(\Phi\) and \(\rho\) are even. Thus (15) is the exact analytic object on
which the packing endpoint involution must act. The unknown is a factorization
of (15) minus one eighth of (14), not the definition of either form.

### 4.2 Exact mixed-parallelogram expansion

The orbit-closed two-shift algebra can be reduced without choosing a window.
For signed shifts \(s,t\), write

\[
a=r_s(x),\quad b=r_t(x),\quad
a_t=r_s(x+t),\quad b_s=r_t(x+s),
\]

and

\[
A=\Delta_sf(x),\quad B=\Delta_tf(x),\quad
H=\Delta_t\Delta_sf(x).
\]

The sum of the ordered \((s,t)\) and \((t,s)\) contributions to local
\(\Gamma_2\) is exactly

\[
\begin{aligned}
\mathfrak G_{s,t}
={}&\frac{ba_t+ab_s}{4}H^2
+\frac{ba_t-ab_s}{2}(A-B)H\\
&+\frac{b(a_t-a)}4A^2
+\frac{a(b_s-b)}4B^2\\
&-\frac{b(a_t-a)+a(b_s-b)}2AB.
\end{aligned}
\tag{16a}
\]

For constant rates \(a_t=a\), \(b_s=b\), every correction disappears:

\[
\boxed{\mathfrak G_{s,t}=\frac{ab}{2}H^2\ge0.}
\tag{16b}
\]

Thus the flat cross-prime sector already is the desired nonnegative
parallelogram square. The hard part is not cross-prime interference itself; it
is the curvature introduced by the Pólya ground-state rates.

That curvature is much smaller data than a free matrix. Put
\(w(x)=4\cosh(x/2)\). For the actual rate

\[
r_s(x)=c_s\frac{\Phi(x+s)}{w(x)},
\]

the coefficient of the only term in (16a) linear in \(H\) factors as

\[
\boxed{
ba_t-ab_s
=c_sc_t\frac{\Phi(x+s+t)}{w(x)}
\left[
\frac{\Phi(x+t)}{w(x+t)}-
\frac{\Phi(x+s)}{w(x+s)}
\right].}
\tag{16c}
\]

So the transport imbalance is governed by the discrete difference of the one
even scalar profile \(\Phi/w\). The remaining \(A^2,B^2,AB\) terms are the
explicit rate-transport differences in (16a); none may be assigned a sign in
isolation.

There is an exact match to the unequal two-embedding algebra already found in
the golden packet. Set

\[
X=ba_t,\qquad Y=ab_s,\qquad D=A-B,
\qquad \delta=\frac{X-Y}{X+Y}.
\]

When \(X+Y>0\), the \(H\)-block becomes positive after one explicit payment:

\[
\begin{aligned}
&\frac{X+Y}{4}H^2+\frac{X-Y}{2}DH
 +\frac{X+Y}{4}D^2\\
&\qquad=\frac{X+Y}{4}(H+\delta D)^2
+\frac{XY}{X+Y}D^2.
\end{aligned}
\tag{16d}
\]

The imbalance \(\delta\) is literally the same
\((w_+-w_-)/(w_++w_-)\) that occurs in the two golden embeddings, and the
second coefficient is the same harmonic-mean remainder. This does not yet
prove the gap: it identifies the exact bill. After summing the reflected
orbit, the translated prime--throat paths must supply the payment
\((X+Y)D^2/4\). Only then may the golden trace split the resulting edge-valued
Born square. If the payment is absent, this factorization route fails.

Equations (16a)--(16d), including nonnegativity of the constant-rate case and
the denominator-free form of (16d), are Lean-verified in
`RHClose/GoldenGamma2Parallelogram.lean` without `sorryAx`.

### 4.3 The payment is exactly the two-path Born square

The payment has a geometric form that removes one layer of guesswork:

\[
\boxed{
\frac{X+Y}{4}H^2+\frac{X-Y}{2}DH+\frac{X+Y}{4}D^2
=\frac14\left[X(H+D)^2+Y(H-D)^2\right].}
\tag{16e}
\]

Write \(f_0=f(x)\), \(f_s=f(x+s)\), \(f_t=f(x+t)\), and
\(f_{st}=f(x+s+t)\). Since

\[
H=f_{st}-f_s-f_t+f_0,
\qquad D=(f_s-f_0)-(f_t-f_0)=f_s-f_t,
\]

the two amplitudes are

\[
\boxed{
H+D=f_{st}-2f_t+f_0,
\qquad
H-D=f_{st}-2f_s+f_0.}
\tag{16f}
\]

They are the bends of the two routes between the opposite vertices of the
same translated parallelogram, one through \(x+t\) and one through \(x+s\).
Exchanging the two intermediate vertices sends
\((X,Y,D)\mapsto(Y,X,-D)\) and leaves (16e) invariant. Thus the local object
on which the packing involution must act is no longer an arbitrary curvature
matrix: it is the Born norm of the two routed shell paths.

For the actual Pólya rates, even their weights are forced. With
\(q=\Phi/w\), \(\rho_0=w_0\Phi_0\), and the definitions of \(X,Y\) above,

\[
\rho_0X=c_sc_t\Phi_0\Phi_{st}q_t,
\qquad
\rho_0Y=c_sc_t\Phi_0\Phi_{st}q_s.
\]

Denote the left side of (16e) by \(\mathfrak B_{s,t}\). Consequently its
integrated weight is

\[
\boxed{
\rho_0\,\mathfrak B_{s,t}
=\frac{c_sc_t\Phi_0\Phi_{st}}4
\left[q_t(H+D)^2+q_s(H-D)^2\right].}
\tag{16g}
\]

The two **analytic path weights** are therefore the scalar curvature profile
at the two intermediate Pólya states. Their imbalance is the already isolated
difference \((q_t-q_s)/(q_t+q_s)\); it is not a fitted coefficient.  Calling
these the two golden packing-embedding weights would require an additional
intertwining statement between the packing projection and the Pólya jump
representation.  That identification has not been proved here.

Applying the same verified unequal-weight square identity to (16e) gives

\[
\begin{aligned}
\frac14\left[X(H+D)^2+Y(H-D)^2\right]
=\frac{X+Y}{4}\Bigg[&\frac18(H+\delta D)^2
+\frac78(H+\delta D)^2\\
&+\frac{4XY}{(X+Y)^2}D^2\Bigg].
\end{aligned}
\tag{16h}
\]

The last two terms are nonnegative for \(X,Y>0\). This is the exact local
golden connector, not yet the gap. The payment may not be added by hand; the
next identity locates it inside the actual generator square and isolates the
residual that remains to be controlled.

Equations (16e)--(16h), both path-bend identities, the forced Pólya weights,
positivity, and invariance
under exchanging the two routes are Lean-verified in
`RHClose/GoldenGamma2Parallelogram.lean`. Together with (16a)--(16d), that
module identifies the exact local golden block.

### 4.4 The complete generator square already contains the payment

Let \(U=J_{0s}\), \(V=J_{t,st}\), \(W=J_{0t}\), and
\(Z=J_{s,st}\) denote the four conductances around the plaquette. The two
intermediate-vertex pieces of the positive generator are

\[
W B-V(A+H)\quad\text{at }x+t,
\qquad
U A-Z(B+H)\quad\text{at }x+s.
\]

The elementary identity

\[
\boxed{
(u\alpha-v\beta)^2
=uv(\alpha-\beta)^2
+(u-v)(u\alpha^2-v\beta^2)}
\tag{16i}
\]

shows that these are not merely related to the required path bends. They
contain them exactly:

\[
\begin{aligned}
&\frac{[WB-V(A+H)]^2}{\rho_t}
+\frac{[UA-Z(B+H)]^2}{\rho_s}\\
={}&\frac{WV}{\rho_t}(H+D)^2
+\frac{UZ}{\rho_s}(H-D)^2+\mathcal R_{s,t},
\end{aligned}
\tag{16j}
\]

where

\[
\boxed{
\begin{aligned}
\mathcal R_{s,t}={}&
\frac{W-V}{\rho_t}\left[WB^2-V(A+H)^2\right]\\
&+\frac{U-Z}{\rho_s}\left[UA^2-Z(B+H)^2\right].
\end{aligned}}
\tag{16k}
\]

Detailed balance gives
\(WV/\rho_t=\rho_0X\) and \(UZ/\rho_s=\rho_0Y\). Hence the first two terms
on the right of (16j) are exactly \(4\rho_0\mathfrak B_{s,t}\). The complete
generator square therefore supplies the entire \(D^2\) payment automatically;
no extra photon term or fitted curvature matrix is needed to create it.

This changes the remaining question. It is now whether the full reflected
signed-shift orbit, including the half-integer throat shifts, makes the
explicit transport residual (16k) cancel or join the other squares
nonnegatively. Equations (16i)--(16k) are Lean-verified by
`weightedDivergence_eq_pathBend_add_transport`, its measure-weighted version,
and `twoIntermediateDivergences_decomposition`. They use no `sorryAx`.

### 4.5 Two more local shortcuts are now ruled out

Reversing the plaquette exchanges \(0\leftrightarrow st\) and
\(s\leftrightarrow t\). Under that map

\[
(U,V,W,Z,\rho_s,\rho_t,A,B,H)
\mapsto
(V,U,Z,W,\rho_t,\rho_s,-A-H,-B-H,H).
\]

Direct substitution into (16k) leaves \(\mathcal R_{s,t}\) unchanged. The
endpoint reflection swaps the two residual summands; it does **not** cancel
them.

Nor do the two unused endpoint-divergence squares dominate the residual for
arbitrary positive conductances. There is a small exact counterexample with

\[
(U,V,W,Z)=(1,1,1,2),\qquad
\rho_0=\rho_s=\rho_t=\rho_{st}=1,
\qquad (A,B,H)=(2,-1,0).
\]

The full four-vertex divergence norm is \(26\), while the two-path bend norm
is \(27\). Their difference is exactly

\[
\boxed{26-27=-1.}
\tag{16l}
\]

This is not a counterexample for the Pólya conductances: the four arbitrary
edge weights above need not come from one \(\Phi\)-profile, and it omits the
rest of the signed-shift and throat orbit. It does prove that neither endpoint
reflection nor a universal four-vertex PSD argument can close the theorem.
The next calculation must use the actual ground-state factorization and the
larger radial orbit. Reflection invariance of the residual and the exact
counterexample (16l) are Lean-verified without `sorryAx`.

## 5. Where the golden involution must enter

The existing finite packing statement transports every shell action before
squaring,

\[
\mathcal I_PK_{P,n}=T_n(P)\mathcal I_P,
\]

and the terminal action is the geometric involution. The finite Born algebra
already separates the golden photon contribution with coefficient \(1/8\) and
leaves an explicit nonnegative embedding remainder
(`GOLDEN_INTERFERENCE_WINDOW_KERNEL_2026-09-12.md:391-442`). The new target is
to lift that algebra from one amplitude square to the **generator square**:

\[
\boxed{
L_P^2-\frac18L_P=A_P^*A_P+R_P,
\qquad R_P\ge0,}
\tag{17}
\]

where \(A_P\) must be built from the actual shell involution and mixed
differences, not from the spectral square root of the left side. The radial
indices in (2) must be present before forming (13); otherwise the earlier
high-frequency obstruction applies.

If the finite forms and invariant measures converge to the Pólya form in the
Mosco/strong-resolvent sense, a uniform version of (17) would pass the spectral
floor to \(L\), yielding (8) and hence RH. This replaces two separately fitted
window limits by one operator convergence theorem, but it does not make that
theorem automatic.

## 6. Falsifiers and next derivation

This route is invalid if:

- \(A_P\) is defined as \((L_P^2-L_P/8)^{1/2}\); that is circular;
- the archimedean half-integer sector is appended after the square rather than
  participating in the mixed terms;
- the finite operators use a window-dependent normalization;
- the proposed finite factorization has a negative eigenvalue on the actual
  degree-zero packing sector;
- convergence is only pointwise on selected windows rather than form/operator
  convergence with the invariant measure;
- the \(1/8\) is inserted independently of the golden orbit projector.

The smallest pointwise coefficient test can already be closed. At one
basepoint take two positive outgoing conductances \(p,q\) and choose edge
differences \(\delta_a=q\), \(\delta_b=-p\). Their weighted divergence
vanishes, but their edge energy is positive. For every \(c>0\),

\[
\boxed{
(p\delta_a+q\delta_b)^2
-c(p\delta_a^2+q\delta_b^2)
=-cpq(p+q)<0.}
\tag{18}
\]

Thus neither \(c=1/8\) nor any other positive constant can arise from a
pointwise one-star positive-semidefinite residual. This is not a counterexample
to the integrated gap: the cancelling edge values cannot be assigned
independently at every translated basepoint, and \(\Gamma_2\) couples those
basepoints by mixed second differences. It is a precise instruction that the
involution must close the **translated parallelogram**, not merely the four
edges at one vertex. Equation (18) and its golden specialization are
Lean-verified in `RHClose/GoldenGamma2LocalObstruction.lean`; all four printed
declarations are free of `sorryAx`.

The next economical calculation is therefore the orbit-closed two-shell
block. Take formal shifts \(a,b\), include
\(x,x\mathbin{\pm}a,x\mathbin{\pm}b,x\mathbin{\pm}a\mathbin{\pm}b\), and retain
the actual translated conductances at every basepoint. The path norm is now
accounted for by (16j). Pair the two explicit transport residuals (16k) under
all four signed orientations after substituting the actual
\(J_s(x)=c_s\Phi(x)\Phi(x+s)\) factorization, with the half-integer throat
shifts present in the same sum. Endpoint reflection alone is known not to
cancel them. The test is whether the larger structured orbit completes those
residuals with the remaining vertex squares to a nonnegative form.
A comparison to the four fixed Weyl channels (3d) belongs to the direct
variance route unless an explicit packing edge lift is supplied. The
half-product terms may not be discarded to save the half-ratio terms.

Failure of that orbit-closed block identifies the absent radial term before
any tower computation. Success would give a concrete identity to transport
through the verified level-167 packing and only then pose cofinally. This is a
symbolic coefficient comparison, not a numerical window search and not an
assumed packing/window map.
