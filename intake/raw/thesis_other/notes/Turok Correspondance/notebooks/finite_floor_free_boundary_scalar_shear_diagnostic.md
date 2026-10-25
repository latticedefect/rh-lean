# Can the finite cosmological floor be a selected physical free boundary?

**Focused audit, 2026-09-08.** The original worktree receipt left the shared letter and thesis
unchanged. This canonical copy accompanies the subsequent integration into the
letter and Chapter 12. It takes the isotropic bounce and gravitational-momentum check in
notebook 172 as established, then asks what action, matter data and anisotropic
conditions would be required to turn that regular minimum into a physical free
boundary.

**Verdict.** The canonical corpus supports a conditional ECKS spin-fluid
mechanism and a metric boundary compatibility test. It does not currently select
the floor as an endpoint. The missing link is not another Friedmann calculation:
it is a Brandt-coupled Einstein-Cartan/Dirac boundary action, including its
fermion and connection boundary data and a derivation of the comoving spin
density. With prescribed matter data, either half of the isotropic solution can
be made a stationary one-sided saddle. The same local conditions also hold on a
cut through the smooth interior bounce, so they do not by themselves prohibit
continuation. Nonzero homogeneous shear may leave a mean-volume bounce, but it
always violates the finite-volume tensor boundary condition.

The companion Sage calculation passes **21/21 symbolic checks**. It verifies the
source coefficient, boundary momenta, exact dust-plus-shear solution, shear
threshold and the instability warning supplied by a standalone wrong-sign
scalar surrogate.

## 1. What the thesis and its sources actually supply

The relevant passages were read as sections, not inferred from isolated search
hits:

- Letter §§5-6 and §11, and notebook 172: the isotropic effective bounce,
  positive acceleration, gravitational momentum test and the existing shear
  counterexample.
- Chapter 4 §§4.2 and 4.6.1-4.6.3: a plaquette/defect description of matter,
  flip actions and several continuum identifications. These sections do not give
  a generally covariant cosmological matter action or a stress tensor for the
  seven negative modes.
- Chapter 12 §§12.1.5-12.1.7: the exact Krein signature and pole statements,
  followed by the explicit hypothesis that the seven-mode sector acts like ECKS
  torsion. Its source script inserts the coefficient of the negative stiff term;
  it does not derive it.
- The Chapter 10 determinant action and the cell-action audit: these supply
  finite operator/Grassmann actions. They contain no lapse, tetrad, spin
  connection or map whose metric variation gives the cosmological source.
- Tzanavaris-Boyle-Turok's perfect-fluid appendix: a matter variational principle
  and its boundary term.
- Poplawski's ECKS sources in the canonical reference corpus: the
  Einstein-Cartan plus Dirac action and the spin-fluid average that produces the
  negative stiff correction.

Thus there **is** a physically motivated microscopic candidate in the cited
source material, but there is no thesis derivation identifying its fermion spin
density with the Brandt negative eigenspace. In particular, a negative Krein norm
is not a negative local energy density.

## 2. Conditional ECKS source and its coefficient

Up to signature conventions, the source action is Einstein-Cartan gravity with
an independent tetrad $e$, spin connection $\omega$ and Dirac field $\psi$,

$$
S_{\rm EC-D}=\int d^4x\left[-\frac{e}{2\kappa}R(e,\omega)
+\frac{ie}{2}e^\mu{}_a
\bigl(\bar\psi\gamma^aD_\mu\psi-(D_\mu\bar\psi)\gamma^a\psi\bigr)
-em\bar\psi\psi\right].
$$

The connection equation is algebraic. Eliminating torsion yields the effective
axial-axial term

$$
\mathcal L_{\rm eff}\supset
\frac{3\kappa e}{16}
(\bar\psi\gamma^5\gamma_a\psi)
(\bar\psi\gamma^5\gamma^a\psi).
$$

For a randomly oriented Weyssenhoff spin fluid, the cited source gives

$$
\rho_{\rm eff}=\rho-\frac{\kappa s^2}{4},\qquad
p_{\rm eff}=p-\frac{\kappa s^2}{4},\qquad
s^2=\frac18(\hbar c n)^2.
$$

If $a$ is dimensionless and $n=n_0a^{-3}$, the spin correction is

$$
\rho_{\rm spin}=p_{\rm spin}=-\frac{S_{\rm ECKS}}{a^6},
\qquad
S_{\rm ECKS}=\frac{\kappa(\hbar c n_0)^2}{32}.
$$

This supplies the coefficient **conditional on the comoving fermion number
density $n_0$**. It does not compute $n_0$ from seven eigenvalues. Matching a
desired floor requires

$$
n_0^2=\frac{32}{\kappa(\hbar c)^2}
\left(Ma_{\min}^3+R_ra_{\min}^2+
\frac{\Lambda}{3C}a_{\min}^6\right),
\qquad C=\frac{8\pi G}{3},
$$

with `hbar=c=1` when using the letter's `C=8 pi G/3` and treating `rho` as
energy density; then `kappa=8 pi G` and `C=kappa/3`. With SI energy density,
the Friedmann coefficient is instead `kappa c^2/3`, so these unit conventions
must not be mixed. This is a matching equation, not a selection law. Poplawski also emphasizes that the negative stiff component is only a
formal decomposition of the spin fluid: it is not a standalone exotic fluid.

## 3. Matter boundary variation

At the coarse-grained fluid level, Tzanavaris-Boyle-Turok give

$$
S_m=\int_D P\,{\rm Vol}_g,
$$

with on-shell boundary variation

$$
\delta S_m\big|_{\partial D}
=\int_{\partial D}
(n\,\delta\Phi+s\,\delta\Theta+b_i\,\delta a^i)\,*u^\flat.
$$

For a nonzero spin fluid at the floor, the matter term can therefore be removed
by fixing $\Phi$ and $\Theta$ and either fixing the parcel labels $a^i$ or setting
$b_i=0$; in the adiabatic case the latter is the irrotational choice. These are
the matter data required by the action used in the free-boundary paper. The
floor is at finite $a$, so the logarithmic divergence of their singular
$a\rightarrow0$, $w=1$ solution is not the issue here.

This is not yet the microscopic ECKS boundary problem. Varying the symmetrized
Dirac action gives, before a fermion boundary term is chosen,

$$
\delta S_D\big|_{\partial D}
=\frac{i}{2}\int_{\partial D}\!\sqrt{|h|}\,n_\mu
\left(\bar\psi\gamma^\mu\delta\psi
-\delta\bar\psi\gamma^\mu\psi\right).
$$

A nonzero spin density therefore requires a prescribed fermionic polarization,
bag-type condition, or another justified boundary term. If both $\delta\psi$
and $\delta\bar\psi$ are left completely free in the raw action, stationarity
requires $n\!\!\!/\,\psi=0$ and $\bar\psi n\!\!\!/=0$; the normal slash is
invertible on a spacelike boundary, so this forces $\psi=0$ and removes the spin
source. The independent spin connection also needs its own boundary treatment.
Neither that treatment nor a Brandt-to-Dirac map is present in the thesis.

The script additionally tests a minimal wrong-sign, shift-symmetric scalar,

$$S_\chi=+\frac12\int\sqrt{-g}\,(\partial\chi)^2.$$

For a homogeneous field, $a^3\dot\chi=Q$ and
$\rho_\chi=p_\chi=-Q^2/(2a^6)$, so $S=Q^2/2$. Its boundary momentum is
$p_\chi=-Q$ up to orientation. A completely free scalar boundary forces
$Q=0$ and therefore removes the floor; Dirichlet data can retain $Q\ne0$ but
then $Q$ is prescribed, not selected. Its kinetic Hessian is negative. This
surrogate is useful precisely because it shows why one cannot replace the ECKS
spin interaction by “a ghost mode” and then infer stability or unitarity.

## 4. Shear test

Write the extrinsic curvature at a finite-volume slice as

$$K^i{}_j=H\delta^i{}_j+\sigma^i{}_j,\qquad
\sigma^i{}_i=0.$$

The gravitational boundary momentum density is

$$
\Pi^i{}_j=a^3(\sigma^i{}_j-2H\delta^i{}_j),
\qquad
\|\Pi\|^2=a^6(\|\sigma\|^2+12H^2).
$$

Therefore the finite-floor condition requires **both** $H=0$ and
$\sigma^i{}_j=0$. For $\sigma^i{}_j={\rm diag}(s,-s,0)$, the norm is
$2a^6s^2$, reproducing the existing counterexample.

For a Bianchi-I test with no anisotropic stress, define
$\sigma^2=\tfrac12\sigma_{ij}\sigma^{ij}=\Sigma^2/a^6$. The mean constraint is

$$
H^2=C\left(\frac{M}{a^3}+\frac{R_r}{a^4}-\frac{S}{a^6}\right)
+\frac{\Lambda}{3}+\frac{\Sigma^2}{3a^6}.
$$

Shear simply reduces the negative stiff coefficient,

$$S_{\rm eff}=S-\frac{\Sigma^2}{3C}.$$

A mean-volume bounce exists only when

$$CS>\frac{\Sigma^2}{3}\qquad
(8\pi G S>\Sigma^2),$$

and its root obeys the isotropic balance with $S$ replaced by $S_{\rm eff}$.
The acceleration at that root remains

$$
\dot H_{\min}=\frac{3CM}{2a_{\min}^3}
+\frac{CR_r}{a_{\min}^4}+\Lambda>0.
$$

For dust, with $V=a^3$ and $D=CS-\Sigma^2/3$,

$$
V(t)=\frac{D}{CM}+\frac94CMt^2.
$$

Thus sufficiently small shear does not destroy the **interior mean-volume
bounce**. It does destroy free-boundary admissibility: for the diagonal example
$s=\Sigma/a^3$, the traceless boundary-momentum norm is $2\Sigma^2$, independent
of the floor size. Moreover, the shear and spin corrections both scale as
$a^{-6}$, so their ratio is constant. Isotropy is preserved if imposed in the
averaged perfect-fluid model, but it is not an attractor established by these
equations. The admissible zero-shear boundary is not an open neighborhood in
anisotropic initial data.

## 5. Interior turning point versus selected boundary

Notebook 172's dust solution, and the shear extension above when $D>0$, are
analytic and even through $t=0$. The bulk equations therefore supply a smooth
continuation. Declaring the domain to be $t\ge0$, imposing zero gravitational
momentum, and prescribing suitable matter data makes the cut locally stationary;
none of those local conditions says that the other half is absent.

A genuinely selected physical boundary still needs all of the following:

1. a specified one-sided class of histories or quotient/topological rule in the
   Lorentzian path integral;
2. the complete Einstein-Cartan gravitational boundary term, including the
   independent connection;
3. a fermion boundary term and admissible nonzero spinor data;
4. a derivation of $n_0$ (hence $S_{\rm ECKS}$) and the scale-factor
   normalization from the proposed finite sector;
5. nonlinear control of anisotropy and spin polarization.

Adding a boundary potential could manufacture a nonzero boundary momentum and
fix the coefficient, but that would insert the selection rule as new boundary
physics. It is not supplied by the current corpus.

## Precise answer to item 2

- **Exact/cited:** ECKS plus an unpolarized fermion spin fluid produces a negative
  $a^{-6}$ correction with
  $S_{\rm ECKS}=\kappa(\hbar c n_0)^2/32$.
- **Conditional calculation:** with that source, the flat isotropic model has the
  unique positive floor and positive acceleration already recorded in notebook
  172; a Bianchi-I mean bounce survives only below the shear threshold above.
- **Boundary result:** a one-sided isotropic cut can satisfy the metric condition
  if the fluid potentials/parcels or microscopic fermion data are prescribed.
  Fully free microscopic matter variation removes the source in the simple
  realizations tested.
- **Open/negative verdict:** the current thesis does not select the slice as a
  physical endpoint, derive $n_0$ from ghost parity, or establish anisotropic or
  quantum stability. The spectral sign split alone supplies none of those facts.
- **Distinct comparison:** this concerns a flat spin/torsion-supported floor. It
  is not the positive-curvature radiation-vacuum bounce already present in the
  Boyle-Turok solutions.

Reproduce with:

```sh
cd "thesis_final/notes/Turok Correspondance/notebooks"
work_sage_dir=$(mktemp -d /tmp/codex-sage-floor.XXXXXX)
DOT_SAGE="$work_sage_dir" sage -python finite_floor_free_boundary_scalar_shear_diagnostic.sage
```

Saved output:
[`_out/finite_floor_free_boundary_scalar_shear_diagnostic.json`](_out/finite_floor_free_boundary_scalar_shear_diagnostic.json).

## Canonical integration scope

The 21 symbolic checks were rerun before integration. They test the displayed
conditional equations and source substitutions, not the full Einstein-Cartan/Dirac
variation or a stability theorem. The spin-fluid coefficient was independently
checked against the held `Refs/papers/poplawski2010.pdf`, equations (8), (13) and
(15). Chapter 12 and the letter use `hbar=c=1`, dimensionless `a`,
`kappa=8 pi G`, and `C=kappa/3` for their matching formulas.

