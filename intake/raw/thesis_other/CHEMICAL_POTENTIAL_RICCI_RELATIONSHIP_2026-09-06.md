# Chemical potentials and the framework's Ricci flow

**Packing/CM follow-up:** [Explicit icosian E₈ operators, CM charge planes, and tested BPS phase flow](</Users/tbids/Projects/New Physics/thesis_final/E8_CM_BPS_HARTNOLL_BRIDGE_2026-09-06.md>) extends this calculation to the 8/16/24 cascade and the Turok/Hartnoll connection.

**2026-09-06.** The relationship is now explicit in two directions: the existing Ricci update is an exact entropy-regularized chemical equilibration step, and it induces a computable evolution of the spectral phases used as Hartnoll chemical potentials. A stronger identification—this edge flow is gradient descent of the Hartnoll gas's fixed free energy—fails the tests below. These statements concern the implemented finite graph flow; they do not identify its parameter with physical time or derive the Einstein field equations.

**Verification:** 77 checks passed in Sage 10.7. Exact rational and interval checks cover the finite identities and obstruction; the two floating-point trajectories contain 1,800 steps in total. Their maximum sampled differences are 0.000633 for the lowest eigenvalue and 0.001837 for the golden eigenvalues; these comparisons are not certified ODE error bounds.

[Sage calculation](</Users/tbids/Projects/New Physics/thesis_final/experiments/sage/chemical_ricci_relationship.sage>) · [Exact certificates and numerical results](</Users/tbids/Projects/New Physics/thesis_final/experiments/sage/_out/chemical_ricci_relationship.json>) · [Run log](</Users/tbids/Projects/New Physics/thesis_final/experiments/sage/_out/chemical_ricci_relationship.log>) · [Plot](</Users/tbids/Projects/New Physics/thesis_final/experiments/sage/_out/chemical_ricci_relationship.png>)

## 1. Fix the objects before identifying them

**Theorem-grade definitions and algebra; identification-grade transfer to the physical framework.** Hartnoll–Yang's local gas has

\[
Z_q=\operatorname{Tr}e^{-\beta H_q+i\theta_q Q_q}
=\frac{1}{1-2r_q\cos\theta_q+r_q^2},\qquad
r_q=q^{-\beta},\qquad \mu_q^{\mathrm H}=\frac{i\theta_q}{\beta}.
\]

Here \(H_q=\log q\,(N_a+N_b)\) and \(Q_q=N_a-N_b\). Their phases specify the gas corresponding to an automorphic gravitational state; they are not an edge-weight evolution law. Their §7.3 separately discusses interactions between spatial tensor factors away from the BKL limit. [Hartnoll–Yang, §§6.1 and 7.3](https://arxiv.org/html/2502.02661v2#S6).

For the weight-two Brandt normalization, \(a_q=2\sqrt q\cos\theta_q\) and \(u=q^{-(\beta+1/2)}\), so the same denominator is \(1-u a_q+q u^2\). The photon is treated separately.

The framework's [actual update](</Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/sage/122c_exact_map_fixed_point_and_contraction.sage:32>) uses nonnegative entries \(W_{ij}\), normalized neighborhood probabilities \(P_{ij}=W_{ij}/d_i\), \(d_i=\sum_jW_{ij}\), and

\[
\kappa_{ij}=1-\frac{W_1(P_i,P_j)}{d_G(i,j)}.
\]

The distance \(d_G\) is the **fixed unweighted ambient graph distance**. The evolving weights determine neighborhood probabilities; they are not the edge lengths used in that distance. The calculation uses zero-idleness Ollivier curvature, not a continuum Ricci tensor or the limiting Lin–Lu–Yau convention. This agrees with [Ollivier's transport definition](https://arxiv.org/abs/math/0701886), with the choices just specified.

Write \(w_e=W_{ij}\) for the upper-triangular representative of each non-loop edge, \(S=\sum_e w_e\), and \(\bar\kappa=\sum_e w_e\kappa_e/S\). The code preserves \(S\), retains each directed-entry ratio, and rescales loops along with the matrix. Its continuous-parameter limit is

\[
\dot w_e=-w_e(\kappa_e-\bar\kappa),\qquad
\dot W_{ii}=\bar\kappa W_{ii}.
\]

A dot denotes the algorithmic parameter \(\rho\). Chapter 4's attractor interpretation calls this a radial parameter; no conversion to seconds or to gas inverse temperature is made here. In formulas covering all entries, set \(\kappa_{ii}=0\) to represent the loop update.

## 2. Exact chemical equilibration at each Ricci step

**Theorem-grade finite identity; computation-grade exact checks.** Normalize the non-loop weights to \(p_e=w_e/S\). For a step \(h>0\) with \(1-h\kappa_e>0\), the implemented update is

\[
p_e^+=\frac{p_e(1-h\kappa_e)}{\sum_f p_f(1-h\kappa_f)}.
\]

Freeze the curvature computed at the current state and define its effective step cost

\[
C_e^{(h)}=-\frac{1}{h}\log(1-h\kappa_e).
\]

Then that same update is the **unique minimizer** over probability vectors \(x\) of

\[
\boxed{\mathcal A_h(x\mid p)=\sum_e C_e^{(h)}x_e
+\frac1h\sum_e x_e\log\frac{x_e}{p_e}.}
\]

Its chemical-potential derivative is

\[
\mu_e^{\mathrm{step}}=C_e^{(h)}+
\frac1h\left(\log\frac{x_e}{p_e}+1\right).
\]

At \(x=p^+\), all these derivatives are equal, as required by fixed-total chemical equilibrium. For every competing \(x\),

\[
\mathcal A_h(x\mid p)-\mathcal A_h(p^+\mid p)
=\frac1hD_{\mathrm{KL}}(x\Vert p^+)\ge0.
\]

This proves the minimizer, including boundary competitors under \(0\log0=0\); strictness follows from equality only when the two probability vectors agree. The positivity and convexity reduction is already in Mathlib's [KLFun](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/.lake/packages/mathlib/Mathlib/InformationTheory/KullbackLeibler/KLFun.lean>). The new calculation verifies the stationarity ratio exactly and the chemical-potential and KL-gap identities with 200-bit intervals at the Brandt state and at an independent symmetric weighting.

Thus there is a precise sense in which the user’s proposed connection holds: **the Ricci algorithm repeatedly equilibrates curvature-dependent costs against an entropy term.** As \(h\to0\), \(C_e^{(h)}\to\kappa_e\). However, both the cost and the reference distribution in \(\mathcal A_h\) change at every step. This is not a proof of one autonomous thermodynamic potential decreasing throughout the flow. Nor does the numerical regularization scale \(1/h\) identify a physical temperature.

This construction gives a variational description of an already specified update. It does not derive the choice of Ollivier curvature from Hartnoll's oscillator action; the same entropy construction applies to other positive multiplicative updates.

## 3. The same flow in transition-probability variables

**Theorem-grade algebra; exact Sage verification.** Define each row's mean curvature by

\[
\bar\kappa_i=\sum_jP_{ij}\kappa_{ij}.
\]

Differentiating \(P_{ij}=W_{ij}/d_i\) cancels the global normalization and gives

\[
\boxed{\dot P_{ij}=P_{ij}(\bar\kappa_i-\kappa_{ij}).}
\]

The exact finite-step version is

\[
P_{ij}^+=\frac{P_{ij}(1-h\kappa_{ij})}{1-h\bar\kappa_i}.
\]

For two positive entries in one row,

\[
\frac{d}{d\rho}\log\frac{P_{ij}}{P_{ik}}
=-(\kappa_{ij}-\kappa_{ik}).
\]

This is the explicit curvature-to-bias law. Integrating it expresses probability ratios through accumulated curvature differences. Curvature acts as a driving cost; the log probability bias is its integrated response. Calling both quantities a chemical potential without specifying which derivative is meant would lose this distinction.

## 4. Ricci flow induces Hartnoll phase evolution

**Theorem-grade spectral perturbation identity under the stated continuation; computation-grade values.** Use

\[
T(\rho)=3P(\rho),\qquad T(0)=B_2(167).
\]

This normalization keeps the photon eigenvalue equal to 3. Reversibility is preserved: with the fixed monodromy matrix \(D\), \(WD=DW^T\), and the instantaneous stationary distribution is

\[
\pi_i=\frac{d_i/D_{ii}}{\sum_jd_j/D_{jj}}.
\]

For a simple eigenvalue \(\lambda_a\) and right eigenvector \(v_a\), the left eigenvector is proportional to \(v_a^T\operatorname{diag}(\pi)\). Hence

\[
\dot\lambda_a=
\frac{v_a^T\operatorname{diag}(\pi)\dot T v_a}
{v_a^T\operatorname{diag}(\pi)v_a},\qquad
\dot T_{ij}=3P_{ij}(\bar\kappa_i-\kappa_{ij}).
\]

Continue the \(q=2\) phase convention by \(\lambda_a=2\sqrt2\cos\theta_a\). For \(|\lambda_a|<2\sqrt2\) and fixed \(\beta\),

\[
\boxed{\dot\mu_a^{\mathrm H}
=-\frac{i}{\beta\sqrt{8-\lambda_a^2}}
\frac{v_a^T\operatorname{diag}(\pi)\dot T v_a}
{v_a^T\operatorname{diag}(\pi)v_a}.}
\]

This is the requested direct map from curvature-driven geometry to chemical-phase motion. It requires the transition kernel and eigenvectors, not just a list of phase values. It is a continuation of the local spectral-factor parametrization: a reweighted \(T(\rho)\) has not thereby become a Hecke operator of a new automorphic form. No canonical deformation of the other prime operators is supplied by this \(q=2\) flow.

### The golden sector closes to an explicit two-dimensional calculation

Let \(P_g\) be the exact projector onto \(x^2+x-1\), and let \(U=I-2P_g\). In this basis \(U\) is the graph automorphism swapping vertices \(4\leftrightarrow6\) and \(7\leftrightarrow8\). The fixed distance, the Brandt starting weights, and the curvature update respect this permutation. Consequently the flow preserves its odd, two-dimensional sector for every step in exact arithmetic.

In the basis \((e_4-e_6,e_8-e_7)\),

\[
T_g=\begin{pmatrix}0&a\\b&-c\end{pmatrix},\quad
a=\frac{3W_{48}}{d_4},\quad
b=\frac{3W_{84}}{d_8},\quad
c=\frac{3W_{78}}{d_8},
\]

\[
\lambda_\pm=\frac{-c\pm\sqrt{c^2+4ab}}2.
\]

At the Brandt state, \(a=b=c=1\), and the exact curvature calculation gives

\[
\dot a=\frac29,\qquad \dot b=\frac49,\qquad
\dot c=-\frac29,\qquad
\dot\lambda_\pm=\frac{2(\lambda_\pm+3)}{9(2\lambda_\pm+1)}.
\]

| Initial mode | Eigenvalue | Initial phase velocity, radians per unit \(\rho\) |
|---|---:|---:|
| Negative golden mode | −1.6180339887… | +0.05920104470… |
| Positive golden mode | +0.6180339887… | −0.13027277774… |

The phase velocities were independently checked against central differences of the exact rational Ricci step, using 200-bit interval arithmetic at two step lengths. Their signs and directions are thus calculated, not assigned.

This also corrects how the earlier source tests should be applied: eight individual edge perturbations could mix golden and even sectors, but the actual symmetric Ricci update cannot. The golden eigenvalues change while the golden subspace remains invisible to the fixed corner vectors \(e_0,e_{11},e_{12}\). Those separate edge probes do not constitute a gravity-induced mixing result.

## 5. Why curvature is not simply the gradient of a fixed free energy

**Computation-grade exact certificate with a theorem-grade local obstruction.** For the edge mobility used in the proposed identification, \(\dot w_e=-w_e(\partial_eF-\overline{\partial F})\), recovering the Ricci field requires \(\partial_eF=\kappa_e\) up to a common offset, or a constant rescaling of \(F\). On the fixed-sum simplex, the one-form \(\sum_e\kappa_e\,dw_e\) must therefore be locally exact.

Choose varying edges \(a=(1,2)\), \(b=(2,9)\), and use \(r=(13,14)\) to compensate their sum. The reduced components are \(\alpha_a=\kappa_a-\kappa_r\), \(\alpha_b=\kappa_b-\kappa_r\). A scalar \(C^2\) potential requires

\[
\partial_b\alpha_a-\partial_a\alpha_b=0.
\]

The test starts with \(W_{ij}=B_{ij}[1+(k+1)^2/101]\) on edge number \(k\) in the saved sorted edge list, retains the directed ratios and loops, then averages with \(UWU\) to preserve sheet swap. At this rational state,

\[
\boxed{\partial_b\alpha_a-\partial_a\alpha_b=\frac{101}{5046}\ne0.}
\]

There is a simple expression behind this value. In the certified optimal-transport chamber, write \(x=W_{12}\), \(y=W_{29}\), \(z=W_{2,11}\). The dual potentials give

\[
\kappa_{12}=-2+2x\left(\frac1{d_1}+\frac1{d_2}\right),\qquad
\kappa_{29}=-2+2y\left(\frac1{d_2}+\frac1{d_9}\right),
\]

and the reference-edge contribution cancels from the curl. Thus

\[
\partial_b\alpha_a-\partial_a\alpha_b
=\frac{2(y-x)}{(x+y+z)^2}
=\frac{101}{5046}
\]

at \((x,y,z)=(105,117,126)/101\).

This is not a finite-difference artifact. Exact PPL primal and dual solutions agree; their positive primal supports connect every source and target node. Such a support contains a positive spanning tree, so sufficiently small changes of the marginal probabilities preserve a feasible optimal plan with the same dual potentials. The rational curvature expressions therefore hold on a neighborhood. The JSON saves the plans, potentials, weights, and derivatives. Independent small rational perturbations also re-solve to the same optimal costs. A nearby rationalized state from the actual numerical trajectory gives a further nonzero-curl witness.

The obstruction excludes this particular autonomous gradient representation, including on the sheet-swap-invariant state space. It does **not** exclude a different mobility, extra state variables, an integrating-factor construction, a nonsmooth formulation outside this claim, or a Lyapunov function not generating the flow. It says nothing against Perelman's continuum theorem.

## 6. The natural local gas free energies also fail a direct descent test

**Computation-grade exact rational results.** Set \(G_u=(I-uT+2u^2I)^{-1}\). Test the dimensionless free energy \(\mathfrak F=-\log Z\), using three explicit \(q=2\) continuations:

- Product over modes: \(Z_{\rm prod}=\det(I-uT+2u^2I)^{-1}\).
- Full equal-prior mixture: \(Z_{\rm mix}=\operatorname{Tr}G_u/15\).
- Non-photon mixture: \(Z_{\rm cusp}=[\operatorname{Tr}G_u-(1-3u+2u^2)^{-1}]/14\).

For the product,

\[
\partial_e\mathfrak F=-u\operatorname{Tr}(G_u\partial_eT),\qquad
\dot{\mathfrak F}=-u\operatorname{Tr}(G_u\dot T).
\]

For a mixture the numerator is instead \(-u\operatorname{Tr}(G_u\partial_eT G_u)\), divided by the appropriate trace. All derivatives include row normalization of \(T\). The photon contribution to the product's derivative is zero, so removing that factor gives the same result.

At \(u=1/100,1/10,1/4\), the vectors \((1,\kappa,\nabla\mathfrak F)\) have exact rank three in every ensemble: no common offset and scalar factor makes these chemical gradients the curvature field. Furthermore all three \(\mathfrak F\)'s initially **increase** along Ricci flow. At \(u=1/10\), the rates are approximately

\[
\dot{\mathfrak F}_{\rm prod}=0.01890337,\quad
\dot{\mathfrak F}_{\rm mix}=0.00268701,\quad
\dot{\mathfrak F}_{\rm cusp}=0.00294920.
\]

This positive derivative excludes descent of these particular functions under any positive semidefinite mobility at the starting state. Their negatives would have the opposite monotonicity, but that sign change does not fix the independent curvature-gradient mismatch. The golden product contribution alone decreases: \(\dot{\mathfrak F}_g=-220/8493\) at \(u=1/10\). Sector redistribution therefore matters; a successful golden-only comparison would not establish a full-module free-energy law.

These are chosen finite ensemble extensions, not a disproof of Hartnoll–Yang's duality or of every possible many-body gravitational action.

## 7. The real density chemical potential couples through the moving measure

**Theorem-grade finite identity; exact coefficient and interval checks.** The existing [graph entropy proof](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/GraphRelativeEntropy.lean>) fixes the generator and stationary measure. Under the present weight flow,

\[
\frac{\dot\pi_i}{\pi_i}=\langle\bar\kappa\rangle_\pi-\bar\kappa_i.
\]

For an auxiliary probability population \(p\) obeying \(\dot p=p(P-I)\), let \(f_i=p_i/\pi_i\) and take the forward relative entropy \(\mathcal H=\sum_i p_i\log f_i\). Its real density chemical potential is \(\log f_i+1\). Direct differentiation gives

\[
\boxed{\dot{\mathcal H}=
-\frac12\sum_{ij}\pi_iP_{ij}(f_i-f_j)(\log f_i-\log f_j)
+\sum_i(p_i-\pi_i)\bar\kappa_i.}
\]

The first term is ordinary chemical equilibration and is nonpositive. The second is work from the changing stationary geometry and has no fixed sign. Using the generator \(3(P-I)\) multiplies the first term by 3, not the second. A physical law relating the population clock to the geometric parameter would be additional input.

This supplies the varying-measure term explicitly anticipated in [Chapter 4's shell/entropy discussion](</Users/tbids/Projects/New Physics/thesis_final/04_substrate/chapter.md:4725>). Maas's discrete entropy gradient flow uses a density-dependent transport metric with logarithmic-mean mobility; it is not Ollivier's \(W_1\) curvature construction. [Maas, §4, especially Corollary 4.8](https://arxiv.org/pdf/1102.5238).

## 8. What the continuum relationship suggests

**Theorem-grade continuum relation; identification-grade proposed application.** Perelman's functional is

\[
\mathcal F(g,f)=\int(R+|\nabla f|^2)e^{-f}\,dV.
\]

At fixed weighted measure its metric gradient involves \(-[\operatorname{Ric}+\nabla^2f]\), giving Ricci flow after the appropriate diffeomorphism. At fixed metric, writing \(u=e^{-f}\), its density derivative is

\[
\frac{\delta\mathcal F}{\delta u}=R+2\Delta f-|\nabla f|^2.
\]

Thus geometry and a density potential can be different variations of **one coupled functional**, rather than identical scalar quantities. This is the continuum relationship relevant to developing the framework's coupled action. Perelman's measure constraint, tensor variation, and diffeomorphism term are essential; replacing them by \(\partial F/\partial w_e=\kappa_e\) is not justified. [Perelman, §1 and first variation](https://arxiv.org/pdf/math/0211159).

Nothing here identifies that density potential with Hartnoll's imaginary charge twist. A derivation connecting the two would need the gravitational state/action map, not a shared use of the word entropy.

## 9. Numerical evolution, limits, and integration into the chapters

**Computation-grade trajectories.** Curvature was recomputed at every step, using steps 0.05 and 0.025 to \(\rho=30\), for 600 and 1,200 steps respectively. These are floating-point GLPK trajectories with a step-size comparison, not interval-validated ODE solutions. Photon preservation and sheet-swap symmetry were checked throughout. The accompanying plot shows the evolving golden phases and lowest eigenvalue.

Both runs first sample a non-photon eigenvalue below \(-2\sqrt2\) at integer parameter \(\rho=12\); the preceding integer sample is inside. Thus a purely imaginary Hartnoll potential for **every** non-photon mode cannot be continued along the whole trajectory using the fixed \(q=2\) real-angle convention. At \(\rho=30\), the finer run has \(\lambda_{\min}\simeq-2.92775\), whereas the two golden eigenvalues remain in the real-phase band. A symmetric rationalization near this saved state has an exact negative principal-minor certificate implying \(\lambda_{\min}<-2.9<-2\sqrt2\). This certifies the saved rational state's spectrum, not the entire intervening numerical path.

The natural algebraic continuation beyond the band allows complex \(\theta\), and hence a real component of \(\mu^{\mathrm H}\). That is an extension of the parametrization, not proof of another tempered automorphic state. The fixed regular-graph Ihara interpretation also requires care after reweighting; the quadratic matrix factor here is a declared spectral continuation.

The results fit the framework as follows:

| Existing work | Relationship established here |
|---|---|
| Ch4 normalized Ricci surgery and attractor | Exact entropy-regularized step principle; explicit row and stationary-measure evolution. |
| Ch5 Brandt Hamiltonian and Ch6 chemical phases | Curvature-to-eigenvalue-to-phase derivative, with a closed golden two-mode restriction. |
| Ch7–8 golden matter and sector assignments | Actual Ricci symmetry preserves the golden sector; arbitrary symmetry-breaking edge probes are not its dynamics. |
| Ch10–11 action and heat-kernel program | Explicit local gas gradients fail the proposed direct identification; a coupled action needs its own measure and mobility. |
| Ch12 gravity/entropy and Ch16 finite entropy results | Density entropy has a calculable geometric work term; fixed-graph entropy monotonicity cannot simply be carried over. |

The initial broad chemical-source audit remains useful as a response calculation. This follow-up identifies the actual flow and changes its interpretation: chemical phases respond to Ricci evolution, each step admits a chemical-equilibrium formulation, and a single Hartnoll free-energy generator has not been obtained.

## Reproduction and evidence scope

Run from the repository root:

```sh
DOT_SAGE=/private/tmp/newphysics-chemical-sage sage thesis_final/experiments/sage/chemical_ricci_relationship.sage
```

The JSON records the Sage version, executable source SHA-256, checks, exact matrices, primal/dual transport certificates, interval calculations, and sampled trajectories. Rational PPL optimization is used for the curvature, derivative, and integrability claims; GLPK floats are restricted to the labeled trajectories. No new Lean certification is claimed.

Corpus searches covered SpherePacking, its Mathlib, ClassicalRH, RiemannHypothesis, and PrimeNumberTheoremAnd, using gradient flow, Ricci flow, chemical potential, relative entropy, Kantorovich, log determinant, Kullback, and KL terms. The reductions reused are [RicciFlow's scalar update](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/ClassicalRH/RicciFlow.lean>), [ChebyshevIhara's phase normalization](</Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final/ClassicalRH/ChebyshevIhara.lean>), the finite graph entropy identity, and Mathlib's KL positivity. RicciFlow.lean's old introductory W-entropy claim is not used; the chapter's September 5 correction controls that issue.

Source reading for this follow-up covered the actual 122c map and the exact-LP and dual-potential implementations in 122 and 124, the current Ch4 flow and entropy sections, the existing chemical-source and heat-kernel reports, Hartnoll's local oscillator construction including PDF equations (78)–(87), Perelman §1, and Maas §4. This is a targeted continuation of the earlier chapter review, not a claim to have reread every chapter or every cited paper in full.
