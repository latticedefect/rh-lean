# Fricke–Pólya matching: the window sign and the correct positive form

12 September 2026. Independent coefficient/domain check accompanying the
active RH proof-path work. The underlying thesis construction is Tom
Blackburn's; this derivation and verification were prepared with AI assistance.

**Result.** Receipt 343 correctly restricts its autocorrelation-weighted
Hecke Laplacian to its tested positive profile. That same formula is not
positive on all smooth even Weil windows. An explicit three-bump window
makes it negative semidefinite, with only the photon kernel at level 167.
The existing `WeightedJumpIdentity` gives the appropriate positive finite
ground-state form; its cross term must be retained in any comparison with
the Pólya energy. Neither result decides the RH discrepancy estimate.

## 1. Source and scope

The [complete receipt 343 source](sage/343_spectral_triple_reentry.sage)
defines
\[
K_g=\sum_n\frac{\Lambda(n)}{\sqrt n}A_g(\log n)
       (\sigma_1(n)I-B_n),\qquad
A_g(u)=\int_{\mathbb R}g(w)g(w+u)\,dw.
\tag{1}
\]
Its header explicitly states: “General Weil test functions can give signed
\(A_g(\log n)\).” The positive-profile calculation remains valid.
The universal target uses `IsWindow`, whose fields are smoothness, evenness
and compact support, without a pointwise sign condition:
[WeilForm.lean](lean_rh_final/RiemannHypothesis/WeilForm.lean).

Sources read before this calculation: receipt 343 in full,
[WeightedJumpIdentity.lean](lean_rh_final/RHClose/WeightedJumpIdentity.lean)
in full, the active cutoff and residual definitions, the relevant height-Gram
definitions, and the measured outputs of older experiments 094 and 070b.
Searches included the SpherePacking, ClassicalRH, RiemannHypothesis and
PrimeNumberTheoremAnd trees under ground-state, weighted-jump, autocorrelation,
Gram and positivity terminology. The scalar reduction used below is the
existing theorem `weighted_jump_identity`, not a new analytic principle.

This note leaves Sol's active Lean files unchanged. It supplies an explicit
domain test and an algebraic adapter for the coefficient comparison.

## 2. An admissible window with exactly known autocorrelations

Let \(\delta=1/100\) and choose the nonzero even smooth bump
\[
\eta(w)=\begin{cases}
\exp\!\left(-\dfrac1{1-(w/\delta)^2}\right),&|w|<\delta,\\
0,&|w|\ge\delta.
\end{cases}
\]
Put \(a=\log2\), \(N=\int\eta^2>0\), and
\[
\boxed{g(w)=3\eta(w)-\eta(w-a)-\eta(w+a).}\tag{2}
\]
This is smooth, even and supported in \([-a-\delta,a+\delta]\), which is
strictly inside \([-\tfrac12\log(9/2),\tfrac12\log(9/2)]\).
Thus it is an admissible window at \(x=9/2\).

The translates are disjoint except when the shift aligns their centers.
Their amplitudes at \((-a,0,a)\) are \((-1,3,-1)\). Therefore
\[
A_g(0)=11N,\qquad A_g(\log2)=-6N,\qquad A_g(\log4)=N.
\tag{3}
\]
At \(\log3\) there is no overlap: the distances to the two possible
nonzero center differences exceed \(2\delta\). Hence \(A_g(\log3)=0\).
The autocorrelation vanishes for \(n\ge5\) by support. All these support
inequalities are separated by positive margins; they do not depend on
numerical integration.

The sign-changing autocorrelation is compatible with its positive-definite
kernel property: its Fourier transform is still \(|\widehat g|^2\ge0\).
Positive definiteness does not mean pointwise nonnegativity at each shift.

## 3. Exact Hecke evaluation: the raw operator is negative

Write \(B=B_2(167)\), \(L_2=3I-B\). The existing good-prime recursion gives
\[
B_4=B^2-2I,\qquad
L_4=7I-B_4=9I-B^2=6L_2-L_2^2.
\]
Only \(n=2,4\) contribute to (1) for (2), and
\(\Lambda(2)=\Lambda(4)=\log2\). Substituting (3) yields
\[
\begin{aligned}
\frac{K_g}{N\log2}
&=-\frac6{\sqrt2}L_2+\frac12L_4\\
&=-3\sqrt2L_2+3L_2-\frac12L_2^2\\
&=\boxed{-3(\sqrt2-1)L_2-\frac12L_2^2.}
\end{aligned}\tag{4}
\]
For the positive reversible Brandt metric \(G=\operatorname{diag}(1/w_i)\),
\(B\) is self-adjoint, has nonnegative entries and row sum three. Hence
\[
\langle v,L_2v\rangle_G
=\frac12\sum_{i,j}G_{ii}B_{ij}(v_i-v_j)^2\ge0.
\]
Self-adjointness also gives
\(\langle v,L_2^2v\rangle_G=\|L_2v\|_G^2\). Consequently
\[
\boxed{\frac{\langle v,K_gv\rangle_G}{N\log2}
=-3(\sqrt2-1)\langle v,L_2v\rangle_G
-\frac12\|L_2v\|_G^2\le0.}\tag{5}
\]
Equality holds precisely on \(\ker L_2\); at level 167 its dimension is one.
For the concrete vector \(v=e_0-e_1\), the exact quotient is
\[
\frac{\langle v,K_gv\rangle_G}{N\log2}=5-18\sqrt2<0.
\]
The result uses only \(B_4=B_2^2-2I\), regularity and reversibility;
no Deligne bound or global RH assertion enters it.

**Status:** theorem-grade hand derivation conditional on the stated matrix
laws, with exact computation-grade verification for the actual level-167
matrices. This refutes an extension of (1)'s positivity to arbitrary windows.
It does not refute receipt 343's restricted claim, the analytic Pólya
identity, or RH.

Because \(\Phi\) is strictly positive, the existing
`polya_quotient_isWindow` also writes this window as \(g=\Phi f\) with an
admissible \(f=g/\Phi\). Passing to Pólya-weighted coordinates does not remove
this domain test. A proof restricted to nonnegative profiles would need a
separate argument recovering the full quadratic-form domain.

## 4. The existing subtraction gives the positive graph analogue

For a reversible matrix \(B_n\) with nonnegative entries and row sum
\(d_n\), put \(L_n=d_nI-B_n\), \(\mu_i=G_{ii}\), and take a positive
vertex profile \(\phi_i\). The test vector \(f_i\) may have either sign.
Use componentwise products in the following identity:
\[
\boxed{
\begin{aligned}
&\langle\phi f,L_n(\phi f)\rangle_G
-\langle\phi,L_n(\phi f^2)\rangle_G\\
&\hspace{1em}=\frac12\sum_{i,j}\mu_i(B_n)_{ij}\phi_i\phi_j(f_i-f_j)^2
\ge0.
\end{aligned}}\tag{6}
\]
**Proof.** Express both left-hand pairings using the reversible edge sum.
At one edge apply the existing polynomial identity
\[
(ax-by)^2-(a-b)(ax^2-by^2)=ab(x-y)^2
\]
with \((a,b,x,y)=(\phi_i,\phi_j,f_i,f_j)\), then sum.
No eigenfunction equation for \(\phi\) is needed. The bilinear subtraction
is essential to this equality.

In symmetric matrix coordinates the right form is represented by
\[
\mathcal L_{n,\phi}
=D_\phi GL_nD_\phi-
\operatorname{diag}\bigl(\phi\odot(GL_n\phi)\bigr),
\quad D_\phi=\operatorname{diag}(\phi_i).
\tag{7}
\]
It is symmetric and annihilates the constant vector. Its off-diagonal
conductances are \(\mu_i(B_n)_{ij}\phi_i\phi_j\), all nonnegative.
Positive prime weights \(\Lambda(n)/\sqrt n\) can be summed outside (6);
the signed autocorrelation is not itself an edge conductance.

This is exactly the graph version of the existing continuum identity
\[
2\bigl(\operatorname{crossCorr}(\phi,\phi f^2;u)
-A_{\phi f}(u)\bigr)
=\int\phi(w)\phi(w+u)(f(w)-f(w+u))^2\,dw.
\tag{8}
\]
Equation (8) is proved in `WeightedJumpIdentity.lean`; (6) reuses its scalar
identity on the finite edges. **Status: theorem-grade algebra; exact symbolic
checks on the actual \(B_2,B_3,B_4\).**

## 5. What the matching must preserve

These calculations distinguish three specified forms:

| Form | Positivity/domain | What is still needed for the RH comparison |
|---|---|---|
| Raw \(\sum_n\Lambda(n)n^{-1/2}A_g(\log n)L_n\) | Positive for receipt 343's positive coefficients; fails on the explicit window (2). | It cannot acquire all-window positivity merely from each \(L_n\ge0\). |
| Height Gram \(\|\sum_Q c_QT_Qv\|_G^2\) | Nonnegative for every real coefficient vector. | Its double-index cross terms require the specified map to the analytic residual. |
| Ground-state edge form (6) | Nonnegative for every real test vector, positive \(\phi\), reversible nonnegative adjacency. | Identify its vertex measure and edge conductances with the log-scale weighted jumps, retaining the archimedean term and the variance correction. |

The established analytic result is
\(W_x(\Phi f)=\mathcal E_\Phi(f)-\tfrac18\operatorname{Var}_{\mu_\Phi}(f)\).
Equations (6)–(8) identify the correct positive square algebra on the energy
side. They do not prove that this energy dominates the variance correction.
That quantitative comparison must survive the actual map and normalization.
It should not be replaced by a positivity claim about the raw signed
autocorrelation weights.

## Verification

[Sage source](sage/fricke_polya_window_control_2026_09_12.sage) and
[receipt](sage/_out/fricke_polya_window_control_2026_09_12.json): **22 checks
pass**, comprising 19 exact algebraic/finite checks and three certified
interval support checks. The proof of bump smoothness and autocorrelation
identities is supplied above; no quadrature or fitted profile is used.
The receipt records source/input hashes and the exact negative witness.
No Lean compilation was run concurrently with Sol's compiler work.
