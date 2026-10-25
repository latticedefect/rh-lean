# Kerr vacuum to the corrected Brandt generator: one candidate bridge

## Verdict

The user hypothesis under investigation is that RH expresses photonic spacetime-vacuum
stability for a substrate of Planck-scale extremal Kerr/Myers–Perry cells, provisionally in
8 spacetime dimensions, with 16D and 24D also under consideration. No inspected source
constructs that physical model or connects its perturbations to zeta. The most concrete bridge
that can presently be stated is a **15-sector collective-coordinate reduction**: derive fifteen
metastable cell sectors, identify them with the right-ideal classes indexing `B2(167)`, and prove
that the reduced physical Hessian and relaxation operator are respectively the weighted Brandt
Dirichlet form and

\[
Q=B-3I.
\]

This is a precise, falsifiable target. It has not been constructed. The existing arithmetic
side supplies the target matrix exactly; every arrow from rotating geometry to that matrix is
still an assumption.

## What the rotating geometry actually gives

Robert Myers' account of the Myers–Perry solution writes an even spacetime dimension as
\(d=2n+2\), with \(n\) independent rotation planes, and gives

\[
\Pi(r)=\prod_{i=1}^{n}(r^2+a_i^2),\qquad
g^{rr}=0\iff \Pi(r)-\mu r=0.
\]

See equations (11), (13), and (21) in [Myers, *Myers-Perry black holes*
(2011)](https://arxiv.org/abs/1111.1903), an author review of the original
[Myers–Perry solution](https://doi.org/10.1016/0003-4916(86)90186-7).  For equal nonzero spins
\(a_i=a\), the horizon polynomial becomes

\[
F(r)=(r^2+a^2)^n-\mu r.
\]

More generally, a positive extremal horizon is a double root of
\(F(r)=\Pi(r)-\mu r\). Since \(r_+>0\) makes \(\Pi(r_+)>0\), logarithmic
differentiation is legitimate, and

\[
0=F'(r_+)=\Pi'(r_+)-\mu,\qquad
\mu=\frac{\Pi(r_+)}{r_+},\qquad
\frac{\Pi'(r_+)}{\Pi(r_+)}
=\sum_{i=1}^n\frac{2r_+}{r_+^2+a_i^2}.
\]

Eliminating \(\mu\) gives the geometric identity

\[
\boxed{\quad \sum_{i=1}^n\frac{r_+^2}{r_+^2+a_i^2}=\frac12.\quad}
\tag{MP-half}
\]

This does **not** require equal spins; it requires the even-dimensional MP horizon equation and a
positive double root. Under the extra equal-spin hypothesis it further gives

\[
F(r_+)=F'(r_+)=0
\quad\Longrightarrow\quad
\mu=\frac{(r_+^2+a^2)^n}{r_+}
=2nr_+(r_+^2+a^2)^{n-1},
\]

and hence

\[
\frac{r_+^2}{a^2}=\frac1{2n-1}=\frac1{d-3},\qquad
\frac{r_+^2}{r_+^2+a^2}=\frac1{d-2},\qquad
\sum_{i=1}^{n}\frac{r_+^2}{r_+^2+a_i^2}=\frac{n}{d-2}=\frac12.
\]

So the equal-spin specialization behind the displayed half is valid: at \(d=8,16,24\), there are
respectively \(n=3,7,11\) spin planes and \(r_+^2/a^2=1/5,1/13,1/21\). This derivation uses the
metric's horizon polynomial and double-root condition. By contrast,
`Framework/Riemann/ExtremalityHalf.lean` defines only the spin count and proves the arithmetic
cancellation \(n/(d-2)=1/2\). It contains no metric, horizon equation, linearized Einstein or
Maxwell equation, boundary condition, canonical energy, or zeta object.

Equal spins also do not make the even-dimensional solution cohomogeneity one: Myers singles out
the odd-dimensional all-equal-spin case for that simplification. A radial perturbation ansatz for
the proposed 8D/16D/24D cells therefore needs an independent justification.

None of these equations relates the extremality half to \(\Re s=1/2\), proves a perturbative
stability statement, or selects the prime 167.

`(MP-half)` is nevertheless a clean candidate for later formalization: define \(\Pi\), assume
\(r_+>0\), \(F(r_+)=0\), and \(F'(r_+)=0\), then prove the finite-sum identity by the product
derivative rule. It would upgrade the current spin-count cancellation to an actual consequence of
the MP horizon equation while making no zeta claim.

The other inspected framework files do not add the missing physics. `DimensionalTower.lean`
defines `spinCount(k)=4k-1` and `vertexCount(k)=4k` and proves numerical identities at the selected
rungs; it does not construct vertices, a horizon complex, or a cell array from the MP metric.
`GravityAlphaLink.lean` proves arithmetic equalities and records shear/compression readings in
comments, but defines no displacement field, elastic tensor, action, stress tensor, or boundary
value problem. The July `Riemann Hypothesis as Vacuum Stability` manuscript contains the Brandt,
Eichler, and Weil architecture but explicitly leaves an analytic/domain transfer open. The
existing photon issue keeps the 8D electromagnetic-shear and 24D uniform/Eisenstein placements
unresolved.

## The arithmetic target, with the correct weights

Let

\[
X=\{0,\ldots,14\}
\]

be the fifteen right-ideal classes of the maximal order in the definite quaternion algebra
ramified at \(167\) and infinity. This is an **arithmetic state set**. It is not an 8-, 16-, or
24-dimensional spacetime or lattice.

`ClassicalRH/BrandtData.lean` gives the explicit nonnegative integer matrix \(B=B_2(167)\),
its row sums \(B\mathbf1=3\mathbf1\), and

\[
w=(2,1,1,1,1,1,1,1,1,1,1,3,1,1,1),\qquad
D=\operatorname{diag}(w),\qquad BD=DB^{T}.
\]

Consequently the continuous-time matrix \(Q=B-3I\) has nonnegative off-diagonal entries and
zero row sums. Its reversible stationary law is

\[
Z=\sum_i\frac1{w_i}=\frac{83}{6},\qquad
\pi_i=\frac{1/w_i}{Z};
\]

thus the thirteen ordinary classes have mass \(6/83\), class 0 has mass \(3/83\), and class 11
has mass \(2/83\). Indeed,

\[
\pi_iB_{ij}=\frac{B_{ij}}{Zw_i}
=\frac{B_{ji}}{Zw_j}=\pi_jB_{ji}.
\]

For a relative-density fluctuation \(f:X\to\mathbb R\) satisfying probability conservation
\(\sum_i\pi_i f_i=0\), the reversible Dirichlet form is

\[
\mathcal E_B(f)
=-\langle f,Qf\rangle_\pi
=\frac12\sum_{i,j}\pi_iB_{ij}(f_i-f_j)^2.
\tag{1}
\]

This is the exact finite stability form associated with the corrected generator. It is
nonnegative, and its kernel on all functions is the constant mode. If \(f=Dx\), then

\[
\mathcal E_B(Dx)
=\frac1Z x^T(3D-BD)x.
\tag{2}
\]

Equation (2) is precisely the matrix object called `M167R` in
`ClassicalRH/DelignePSD167.lean`; that file proves its positive semidefiniteness by an exact
\(LDL^T\) certificate with fourteen positive pivots and one zero pivot. This change of variables
also explains why \(3I-B\), although a valid generator with a weighted inner product, is not the
symmetric Euclidean Hessian. The Euclidean Hessian is \(3D-BD\).

## Candidate physical realization: a fifteen-sector cell Hessian

Take a regulated stationary cell background \((\mathcal M_d,\bar g_\epsilon)\), initially with
positive surface gravity \(\kappa_\epsilon>0\), tending to the desired equal-spin extremal
Myers–Perry geometry as \(\epsilon\downarrow0\). Let \(\mathcal T'_\epsilon\) be the space of
linearized initial data after imposing the constraints and quotienting pure gauge and stationary
parameter variations.

The proposed bridge requires fifteen geometrically constructed collective modes or sectors
\(h_i\), together with a map

\[
U_\epsilon:\mathbb R^{15}\longrightarrow\mathcal T'_\epsilon,
\]

and a positive scale \(c_\epsilon\), such that for every mean-zero \(f\)

\[
\boxed{\quad
\mathcal E^{\rm phys}_\epsilon(U_\epsilon f,U_\epsilon f)
=c_\epsilon\mathcal E_B(f).
\quad}
\tag{3}
\]

Here \(\mathcal E^{\rm phys}\) may be a gauge-reduced canonical-energy form, or a rigorously
defined Euclidean/free-energy second variation. If localized amplitudes are the \(x_i\) of (2)
and the quadratic term is written as \(x^TH^{\rm phys}x\), the experimentally checkable matrix
condition is

\[
\boxed{\quad
H^{\rm phys}_{ij}=\frac{c_\epsilon}{Z}
\bigl(3w_i\delta_{ij}-B_{ij}w_j\bigr).
\quad}
\tag{4}
\]

The off-diagonal entries of (4) say that interface stiffnesses are proportional to the number of
degree-2 transition channels; Eichler reciprocity makes the Hessian symmetric. This is much
stronger than matching a dimension, a trace, or an eigenvalue.

There is a parallel entropy formulation. For probabilities
\(p_i=\pi_i(1+\varepsilon f_i)\), direct Taylor expansion gives

\[
D(p\Vert\pi)=\frac{\varepsilon^2}{2}\sum_i\pi_i f_i^2+O(\varepsilon^3).
\]

If the coarse-grained cell dynamics is

\[
\dot p=Q^Tp,
\]

detailed balance gives \(\dot f=Qf\), and therefore

\[
-\frac d{dt}D(p\Vert\pi)
=\varepsilon^2\mathcal E_B(f)+O(\varepsilon^3).
\tag{5}
\]

Thus the entropy Hessian supplies the fluctuation norm, while its quadratic dissipation supplies
the Brandt stability form. To derive the dynamics as well as the quadratic form, the required
intertwining is

\[
C_\epsilon\mathcal L^{\rm eff}_\epsilon U_\epsilon
=\gamma_\epsilon Q,
\qquad C_\epsilon U_\epsilon=I,
\tag{6}
\]

where \(\mathcal L^{\rm eff}\) is an explicitly defined coarse-grained open-system generator.
Vacuum Einstein evolution itself is hyperbolic and reversible; replacing it by a Markov
relaxation is additional physics, normally requiring horizon/environment tracing and a specified
scaling limit.

## Boundary and domain conditions that (3) needs

For a subextremal vacuum black hole, Hollands and Wald define canonical energy on constrained,
axisymmetric perturbations with vanishing linearized ADM mass, momentum, and angular momenta,
specific horizon gauge conditions, and a quotient by gauge and stationary perturbations. They
relate it to

\[
\mathcal E=\delta^2M-\sum_A\Omega_A\delta^2J_A
-\frac{\kappa}{8\pi}\delta^2A
\]

and establish positive horizon and null-infinity fluxes under their hypotheses; see
[Hollands–Wald (2012)](https://arxiv.org/abs/1201.0463). A proposed cell calculation should use at
least the corresponding conditions:

1. linearized vacuum constraints, or coupled Einstein–Maxwell constraints if “photon” means a
   Maxwell perturbation;
2. axisymmetry in every rotating plane used by the canonical-energy theorem;
3. asymptotically flat decay and zero linearized ADM charges;
4. regular horizon gauge, with pure gauge and stationary-family directions removed;
5. vanishing or explicitly accounted symplectic flux at every artificial cell interface;
6. periodic or reflecting boundary conditions on a finite cell array before a controlled
   thermodynamic limit.

If the fluctuating field is genuinely electromagnetic rather than a gravitational shear mode,
[Prabhu–Wald (2017)](https://arxiv.org/abs/1708.03248) supplies a relevant but narrower result:
positivity of canonical energy for axisymmetric Maxwell perturbations of stationary-axisymmetric
vacuum black holes with nondegenerate horizons. Their extremal extension requires the initial
perturbation to vanish near the horizon, so it does not by itself establish the proposed
extremal-cell bridge.

Exact extremality is a separate analytic problem. Hollands–Wald assume a bifurcate horizon and
\(\kappa>0\). One must either prove that the regulated forms and domains converge as
\(\epsilon\downarrow0\), or build an extremal-horizon canonical energy with its own boundary
conditions. This cannot be skipped: extremal horizons can carry conserved quantities and
derivative growth even for linear scalar waves, as shown by
[Aretakis (2012)](https://arxiv.org/abs/1206.6598). The cited result is a warning about the
extremal limit, not a theorem that the proposed higher-dimensional gravitational cell is
unstable.

## The photon mode requires a spatial factor

The constant arithmetic vector is killed by \(Q\). At this stage it is a conserved internal
occupation mode, not a propagating photon. A cell array would require a separate position or
Bloch variable. A minimal long-wavelength target is

\[
H(k)=c(3D-BD)+\rho_{\rm sh}|k|^2P_{\gamma}+O(|k|^4),
\tag{7}
\]

where \(P_\gamma\) projects to the internal Eisenstein zero direction: the constant vector in
relative-density \(f\)-coordinates, equivalently \(D^{-1}\mathbf1\) in the localized
\(x\)-coordinates of (2). The coefficient
\(\rho_{\rm sh}>0\) is derived from a physical shear calculation. Equation (7), together with
the appropriate gauge constraints, would turn the internal zero mode into a massless dispersing
branch. It also shows what is needed to reconcile the open issue
`issues/Open/0003-photon-8d-shear-vs-24d-symmetric-mode.md`: an 8D shear stiffness and a
24D-labelled uniform arithmetic sector could be two factors of one mode only after an explicit
dimensional reduction supplies (7). The current sources do not supply it.

Unitarity does not repair this gap. Black-hole quasinormal frequencies are generally complex
resonances under ingoing/outgoing boundary conditions; a unitary underlying evolution does not
make resonance poles real. See, for example, the primary perturbation analysis and discussion of
complex quasinormal frequencies in [Green et al. (2024)](https://arxiv.org/abs/2210.15935).

## Exact assumptions and present status

The proposed bridge becomes a theorem only after proving all of the following.

- **G1 — cell solution:** an 8D, 16D, or 24D stationary cell or periodic cell-array solution,
  with a controlled equal-spin extremal limit.
- **G2 — arithmetic sectors:** fifteen low-energy configurations derived from that geometry and
  canonically labelled by the right-ideal classes at level 167. This must explain both 15 and
  167; spin counts \(3,7,11\) do neither.
- **G3 — weights:** a geometric measure calculation producing the symmetry/automorphism factors
  \(w=(2,1,\ldots,1,3,1,1,1)\) and equilibrium \(\pi\propto1/w\).
- **G4 — transitions:** instanton, interface, or scattering-channel counts producing rates
  \(k_{ij}=\gamma B_{ij}\), including the multiplicities 2 and 3 at the enhanced-automorphism
  classes.
- **G5 — form identity:** a constrained second-variation calculation proving (3) or the entrywise
  Hessian formula (4), including control of all modes orthogonal to the collective subspace.
- **G6 — dynamics:** a coarse-graining limit proving the intertwining (6), rather than postulating
  a Markov semigroup.
- **G7 — extremal domain:** convergence or a direct construction at \(\kappa=0\), with horizon,
  infinity, gauge, and interface boundary terms controlled.
- **G8 — photon dispersion:** derivation of the shear coefficient and spatial term in (7).
- **G9 — arithmetic transfer:** a family of explicit maps from admissible Weil windows to the
  cell/tower fluctuation spaces that transports the required quantitative lower bound at every
  \(x>1\), including the constant/photon coefficient and the prime and archimedean jump terms.

G1–G8 are absent from the inspected Kerr/cascade and RH sources. G9 is also absent. In
particular, the finite positivity of (1) or (2) only controls mean-zero internal fluctuations.
The exact window-side criterion in `RiemannHypothesis/GroundState.lean` requires

\[
2M_0(g)^2+E_{\rm arch}(g)+E_{{\rm prime},x}(g)
\ge \kappa(x)\int g^2
\]

for every admissible \(g\) and every \(x>1\). A valid transfer must send the constant component to
the pole term \(2M_0(g)^2\), send graph differences to the archimedean and prime translation
differences, preserve the relevant norm, and produce the full \(\kappa(x)\) floor. A positive
gap for the single finite matrix \(B_2(167)\) is insufficient.

The first decisive calculation is therefore (4): construct the regulated cell background,
extract fifteen gauge-invariant low modes, and compute their physical Gram and Hessian matrices.
Failure of the generalized eigenvalues or the two exceptional weight ratios to match the Brandt
data falsifies this candidate bridge before any claim about RH is made.
