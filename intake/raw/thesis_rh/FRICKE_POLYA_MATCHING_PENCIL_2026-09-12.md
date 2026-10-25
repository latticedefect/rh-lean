# The golden diagonal and the Fricke–Pólya matching pencil

12 September 2026. Tom Blackburn's thesis construction; algebraic elaboration
and verification prepared with AI assistance. This note follows the user's
observation that the diagonal should be supplied by the golden identity.

**Result.** On the golden sector, the polynomial identity supplies the identity
operator, and the Hecke–2 Laplacian minus one eighth of that identity has an
explicit positive square decomposition. This gives a concrete transformation
of a proposed window lift into the vector required by Sol's current
`GoldenPrimeWaveDirichletMatch`. The transformation is proved below; the
window lift and its two convergence estimates are stated as hypotheses.

## 1. The diagonal supplied by the golden polynomial

Use the reciprocal Eichler metric \(G=\operatorname{diag}(1/w_i)\). At a
golden level \(P>2\), let \(V_g\subseteq\mathbb R^{H_P}\) be a Hecke-invariant
golden subspace, and let \(B_g=T_2|_{V_g}\). Then
\[
B_g^2+B_g-I_g=0,\qquad B_g^*=B_g. \tag{1}
\]
In particular, this is an **operator identity**, not only a trace calculation:
\[
\boxed{I_g=B_g^2+B_g,\qquad
\|u\|_G^2=\|B_gu\|_G^2+\langle u,B_gu\rangle_G.} \tag{2}
\]
The second summand alone need not be positive. Their sum is exactly the norm.
In a nonorthonormal basis with Gram matrix \(G_g\), the corresponding matrix
identity is \(G_g=B_g^TG_gB_g+G_gB_g\).

For the actual level-167 odd block, \(B_g=-\begin{pmatrix}0&1\\1&1\end{pmatrix}\).
The full two-dimensional orbit has trace \(-1\), so the separate normalization
identity is
\[
\lambda_g=\frac{(\operatorname{tr}B_g)^2}{4\cdot2}=\frac18. \tag{3}
\]
Equations (1) and (3) already occur in the thesis construction and
`GoldenEighth.lean`. Here \(2\) is the fixed Hecke prime; \(P\) is the varying
level prime. The trace in (3) belongs to one two-dimensional orbit, even when
several copies are present.

## 2. The explicit positive pencil

Put \(L_{2,g}=3I_g-B_g\). Expanding a square and using (1),
\[
\begin{aligned}
\tfrac12(B_g-\tfrac12 I_g)^2
&=\tfrac12(B_g^2-B_g+\tfrac14I_g)\\
&=\tfrac58I_g-B_g.
\end{aligned}
\]
Consequently the operator pencil is
\[
\boxed{L_{2,g}-\lambda I_g
=\tfrac12(B_g-\tfrac12I_g)^2+(\tfrac{19}{8}-\lambda)I_g.} \tag{4}
\]
At the golden coefficient,
\[
\boxed{L_{2,g}-\tfrac18 I_g
=\tfrac12(B_g-\tfrac12I_g)^2+\tfrac94 I_g>0.} \tag{5}
\]
This is a finite operator proof using self-adjointness and the golden
polynomial. It uses no critical-circle bound. Its lower bound is \(9/4\);
the exact least eigenvalue is \((27-4\sqrt5)/8\).

The actual carrier in `InvoluteQToP.lean` includes all prime powers:
\[
A_P=\sum_{1\le n\le P}\beta_n L_{P,n},\quad
\beta_n=\frac{\Lambda(n)}{\sqrt n},\quad
L_{P,n}=d_{P,n}I-T_n,\qquad
d_{P,n}=\begin{cases}1&n=P,\\\sigma_1(n)&n<P.\end{cases} \tag{6}
\]
All \(L_{P,n}\) are positive semidefinite in \(G\), by the nonnegative entries,
row sums and Eichler reversibility. Commutation with \(T_2\) ensures that its
golden kernel is invariant. Restrict (6) to this invariant space and use (4):
\[
\boxed{
A_{P,g}-\tfrac18I_g
=\frac{\beta_2}{2}(B_g-\tfrac12I_g)^2
+\frac{19\beta_2-1}{8}I_g
+\sum_{\substack{1\le n\le P\\n\ne2}}\beta_n L_{P,n}|_{V_g}.} \tag{7}
\]
Every summand is positive semidefinite, and the middle one is strictly
positive. Indeed \(\log2=\int_1^2dt/t\ge1/2\) and \(\sqrt2\le2\), so

\[
\beta_2\ge\tfrac14,\qquad
A_{P,g}\ge\tfrac{19}{32}I_g,\qquad
A_{P,g}-\tfrac18I_g\ge\tfrac{15}{32}I_g. \tag{8}
\]

These are graph-normalized bounds. Identifying them with continuum energies
requires the same norm and energy normalization, as specified next.

## 3. A concrete adapter into Sol's positive carrier

Since (8) proves invertibility and positivity, define, on \(V_g\),
\[
\boxed{S_P=\left(I_g-\tfrac18 A_{P,g}^{-1}\right)^{1/2}.} \tag{9}
\]
This is the positive square root of a known finite positive operator. It does
not take a square root of an unproved Pólya residual. All its eigenvalues
lie in \([\sqrt{15/19},1)\), by (8). Spectral calculus gives
\[
S_P^*A_{P,g}S_P=A_{P,g}-\tfrac18I_g. \tag{10}
\]
Therefore, for **any** proposed linear window lift \(U_Pf\in V_g\), the
explicit output vector is
\[
\boxed{v_P[f]=S_PU_Pf,\qquad
\langle v_P[f],A_Pv_P[f]\rangle_G
=\langle U_Pf,A_PU_Pf\rangle_G-\tfrac18\|U_Pf\|_G^2.} \tag{11}
\]
This supplies the diagonal subtraction inside a positive Dirichlet carrier.
The remaining lift \(U_P\) must be constructed independently of the target
residual. Formula (11) is the explicit **adapter**, not a claim that a
continuum-to-Brandt map has already been constructed here.

**Scale must be explicit.** Using the unscaled \(A_P\) in both (11) and the
energy matching below would force a continuum bound of at least \(19/32\)
times the variance. That is stronger than the requested \(1/8\) bound;
the unscaled proposal is consequently a substantive extra condition.
It must not be assumed from the golden identity.

There is an exact version with a disclosed arithmetic scale. Let
\(a_P=\lambda_{\min}(A_{P,g})>0\), and fix \(\alpha_P\ge1/(8a_P)\).
Then set
\[
\boxed{S_{P,\alpha}=(\alpha_PI_g-\tfrac18A_{P,g}^{-1})^{1/2}.} \tag{11a}
\]
The graph carrier remains Sol's original \(A_P\), and
\[
\boxed{\langle S_{P,\alpha}u,A_PS_{P,\alpha}u\rangle_G
=\alpha_P\langle u,A_Pu\rangle_G-\tfrac18\|u\|_G^2.} \tag{11b}
\]
One completely specified trial normalization is
\(\alpha_P=1/(8a_P)\): it is fixed by the graph before choosing a window and
makes the least eigenvalue of \(\alpha_PA_{P,g}\) exactly \(1/8\).
This choice is a proposed normalization, not a derived continuum identification.
It may be tested against that identification without fitting individual windows.

## 4. The exact two estimates the window lift must satisfy

For a real smooth even compact window \(f\), write
\[
\begin{aligned}
\mathcal E_P(f)&=\mathcal E_{\Phi,\mathrm{Levy}}(f)
+\sum_{n\le P}\beta_n\int_{\mathbb R}\Phi(w)\Phi(w+\log n)
 [f(w)-f(w+\log n)]^2\,dw,\\
\mathcal V(f)&=\operatorname{Var}_{\mu_\Phi}(f),\qquad
R_P(f)=\mathcal E_P(f)-\tfrac18\mathcal V(f).
\end{aligned} \tag{12}
\]
The measure is the thesis's normalized `polyaMeasure`; its normalization must
be preserved, rather than fitted separately for each test function.

Fix arithmetic metrics and linear lifts before testing \(f\). Define
\[
e_P(f)=\langle U_Pf,A_PU_Pf\rangle_G-\mathcal E_P(f),\qquad
n_P(f)=\|U_Pf\|_G^2-\mathcal V(f). \tag{13}
\]
Combining (11)–(13) gives the exact, useful discrepancy equation
\[
\boxed{
\langle v_P[f],A_Pv_P[f]\rangle_G-R_P(f)
=e_P(f)-\tfrac18 n_P(f).} \tag{14}
\]
Thus \(e_P(f)\to0\) and \(n_P(f)\to0\), along cofinal golden levels, suffice
for Sol's `GoldenPrimeWaveDirichletMatch` (together with its stated level
enumeration hypotheses). The existing analytic limit and finite positivity
then supply the conditional RH conclusion. This is a sufficient refinement
of Sol's discrepancy condition, not a proof of the two limits.

For the scaled version (11a), replace the first term in \(e_P(f)\) by
\(\alpha_P\langle U_Pf,A_PU_Pf\rangle_G\), and use
\(v_P[f]=S_{P,\alpha}U_Pf\). Equation (14) is unchanged. This is the version
that permits an independently justified graph-to-continuum energy scale.

For a finite list of windows \(f_1,\ldots,f_m\), put \(U=(U_Pf_1,\ldots,U_Pf_m)\)
and form the covariance matrix \(V_{ij}=\operatorname{Cov}_{\mu_\Phi}(f_i,f_j)\)
and the polarized energy matrix \(D_{P,ij}=\mathcal E_P(f_i,f_j)\). The same
calculation is the matrix pencil
\[
\boxed{
U^TG(A_P-\lambda I)U-(D_P-\lambda V)
=(U^TGA_PU-D_P)-\lambda(U^TGU-V).} \tag{15}
\]
Evaluate it at \(\lambda=1/8\). Off-diagonal entries are essential: checking
only individual window energies does not check their mixtures. A finite
successful test would establish only its stated test-space result.

There is also a dimension requirement. If all lifts land in spaces of
dimension at most \(r\), then their covariance Gram matrices have rank at
most \(r\). They cannot converge on \(r+1\) independent centered windows to a
positive definite covariance matrix. A linear all-window construction using
only golden sectors therefore needs unbounded total golden dimension, or a
different carrier. A single two-dimensional orbit at level 167 is enough for
the local identity (5), but does not itself supply that all-window lift.

## 5. Distinguishing the two diagonal operations

The previous ground-state identity, for a positive vertex profile \(\phi\), is
\[
\mathcal D_{\phi,P}(F)
=\langle\phi F,A_P\phi F\rangle_G
-\sum_i G_{ii}\phi_i(A_P\phi)_iF_i^2. \tag{16}
\]
Its sitewise diagonal is \(C_\phi=\operatorname{diag}(\phi\odot GA_P\phi)\).
Equation (1) supplies \(I_g\); it does not by itself identify the restriction
of \(C_\phi\) to the golden subspace with \(G_g/8\).
For example, \(\phi=\mathbf1\) gives \(C_\phi=0\), since the photon
is in the kernel. Likewise \(A_P\mathbf1=0\) implies that merely subtracting
a photon component from a vector leaves its Dirichlet energy unchanged.

The precise golden-diagonal proposal is instead (11): after the lift matches
the variance norm, the golden-sector spectral transformation absorbs the
one-eighth identity term. This retains the user's mechanism while keeping
the ground-state site potential and the covariance correction distinct.

## Sources and verification

- [Chapter 5, golden Fricke sector](../05_brandt_hamiltonian/chapter.md),
  particularly the identity near line 3381.
- [GoldenEighth.lean](lean_rh_final/RHClose/GoldenEighth.lean): existing orbit
  normalization and conditional gap equivalence.
- [InvoluteQToP.lean](lean_rh_final/RHClose/InvoluteQToP.lean): current positive
  linear carrier, literal \(n\le P\) cutoff, and conditional matching theorem.
- [Previous finite ground-state derivation](FRICKE_POLYA_WINDOW_MATCH_2026-09-12.md).
- Older experiments 094 and 070b were consulted. In particular 094's saved
  matrix correlation is approximately 0.7168 and does not certify an isometry
  or the two limits in (13). Its interpretation paragraph is not such a proof.
- [Exact Sage verification](sage/fricke_polya_matching_pencil_2026_09_12.sage)
  and [receipt](sage/_out/fricke_polya_matching_pencil_2026_09_12.json).
  **28 exact checks pass.** They concern finite algebra and actual level-167
  matrices, including a rational-coefficient control for the scaled adapter; they do
  not certify the analytic transport limits. No concurrent Lean compilation
  or changes to Sol's active Lean files are required.
