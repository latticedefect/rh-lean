# The actual perfect-square action: uniform states, Kerr exteriors and stability

Continuation for Tom Blackburn's framework, 12 September 2026.

**Result.** The finite action already written in Chapter 4 selects uniform fields
as its only zero-energy configurations on the connected Brandt graph. The
source-free continuum perfect-square action also forces its scalar to be
constant in a regular stationary, axisymmetric Kerr exterior with constant
asymptotic data. The latter statement holds for the full scalar equation,
not only for its zero-square branch, and includes extremal Kerr.

These are conditional equilibrium theorems. They are not a derivation of
8D-to-4D reduction or a proof of dynamical stability. In fact, the unconstrained
Lorentzian scalar action has an indefinite kinetic form. The scalar-to-metric
dictionary and a physical constraint or stable completion remain essential.

[Exact receipt](sage/perfect_square_kerr_exterior_2026_09_12.sage): **33 checks pass**.
[Machine-readable output](sage/_out/perfect_square_kerr_exterior_2026_09_12.json).
The proofs involving boundary conditions are written below; finite symbolic
checks do not replace those arguments. No new Lean certification is claimed.

## 1. Use the existing action, keeping the fields distinct

The relevant source is [receipt 194](sage/194_perfect_square_maxwell_bianchi_completion.sage),
read in full, and its current Chapter 4 discussion of the interacting perfect
square. It uses

\[
X=\Box\sigma+\lambda(\nabla\sigma)^2,\qquad
\mathcal L_{\rm PS}=-\tfrac12 X^2.
\]

This σ is the distinguished conformal/packing scalar of the proposed action.
It is not automatically the internal-volume scalar of the preceding
[Kaluza–Klein control](ES_KERR_REDUCTION_MECHANISMS_2026-09-12.md), nor the load u.
The previous control's equation Rμν=12∂μσ∂νσ cannot be transferred to this action
by reusing the same letter.

Receipt 194's equivalent auxiliary Lagrangian is

\[
\mathcal L_{\rm aux}=-\nabla f\cdot\nabla\sigma
                 +\lambda f(\nabla\sigma)^2+\tfrac12f^2.
\]

For now set the Maxwell field and other matter to zero and assume the potential
has no σ-dependent source throughout the field range being considered. After
any constant vacuum term is separated, the equations are

\[
f+X=0,\qquad
\Box f-2\lambda\nabla_\mu(f\nabla^\mu\sigma)=0.\tag{1}
\]

The potential assumption matters: in the full source, the second equation has
the additional terms −W,σ−Z,σF²/4. The boundary proof below does not establish
the same conclusion for arbitrary such sources.

## 2. Exact finite theorem on the actual Brandt graph

Recompute B=B₂(167) from Sage's Brandt module and use

\[
H=3I-B,\qquad G=\operatorname{diag}(1/w_i),
\]

where wᵢ are the module's monodromy weights, as in receipt 202. The exact
calculation verifies B≥0 entrywise, G>0, GH=HᵀG, H1=0 and rank H=14.
Thus its weighted graph is connected. Loops do not contribute to differences.

Define the already proposed carré du champ and action by

\[
\Gamma_i(s,s)=\tfrac12\sum_jB_{ij}(s_i-s_j)^2,
\quad Q(s)=Hs-\lambda\Gamma(s,s),
\quad S_B(s)=\tfrac12 Q(s)^TGQ(s).
\]

**Theorem A.** For every real λ, Sᴮ(s)=0 if and only if s is constant.

**Proof.** Weighted self-adjointness and the constant kernel give 1ᵀGH=0.
The exact Dirichlet identity is

\[
\mathcal E(s)=s^TGHs
 =\tfrac12\sum_{i,j}G_{ii}B_{ij}(s_i-s_j)^2
 =\mathbf1^TG\Gamma(s,s).
\]

Since G is positive, zero action means Q(s)=0. Multiplying by 1ᵀG yields

\[
0=\mathbf1^TGQ(s)=-\lambda\mathcal E(s).
\]

For λ≠0 every edge difference must vanish, and connectedness makes s constant.
For λ=0, Q=Hs=0 and the one-dimensional kernel gives the same result. Constants
conversely make Hs and Γ vanish. This proves both directions. ∎

Because Sᴮ≥0 and constants attain zero, these are precisely the global
minimizers. This argument is not specific to 167: it holds for every finite
connected reversible graph with positive vertex weights. The chosen level
fixes the particular operator and its rates, not the general uniformity theorem.

The exact exponential response on this same finite graph has the same zero
set. For λ≠0, let Ωᵢ=exp(λsᵢ)>0 and
Eᵢ=(HΩ)ᵢ/(λΩᵢ). Then E=0 iff HΩ=0 iff Ω is constant iff s is constant.
This does not equate E with Hs−λΓ at nonzero spacing: the latter truncates
higher powers. The agreement is of their zero sets under these assumptions.

### What the finite minimum stabilizes

The action is exactly invariant under s↦s+c1. It removes relative variation
at its minima but does not choose the common value c. At a constant background,

\[
S_B(c\mathbf1+\epsilon v)
 =\tfrac12\epsilon^2v^TGH^2v+O(\epsilon^3),
\qquad \operatorname{Hess}S_B=GH^2.
\]

It is strictly positive on the weighted mean-zero subspace. On that subspace
the spectral gap of H is

\[
\alpha=0.360673320508573164723167551891\ldots>0.
\]

The receipt isolates the eigenvalue algebraically and records its minimal
polynomial; the printed decimal is only a display of that exact algebraic root.
The corresponding Hessian/linear-relaxation gap is α². On the golden pair the
two H² eigenvalues are exactly

\[
\boxed{\frac{27-7\sqrt5}{2},\qquad\frac{27+7\sqrt5}{2}.}
\]

If the dynamics is explicitly chosen as the G-gradient flow
ds/dτ=−G⁻¹∇Sᴮ, the weighted mean is conserved by shift symmetry, and linear
perturbations satisfy dv/dτ=−H²v. Local exponential convergence to the constant
state with that mean follows: on the fixed-mean hyperplane the smooth Hessian
remains positive definite in a small ball, giving
d||v||²_G/dτ≤−2m||v||²_G for some m>0. This also keeps an initially sufficiently
small solution in the ball.

That is a conditional local relaxation theorem. It does not prove convergence
from every initial configuration, identify τ with proper time, or prove the
Lorentzian evolution discussed in §6 stable. Spatially uniform values on a
single finite cell also need not be constant across spacetime.

## 3. A nonconstant scalar can have zero stress in this action

The Hilbert stress from the auxiliary Lagrangian is

\[
T_{\mu\nu}=\nabla_\mu f\nabla_\nu\sigma
 +\nabla_\nu f\nabla_\mu\sigma
 -2\lambda f\nabla_\mu\sigma\nabla_\nu\sigma
 +g_{\mu\nu}\mathcal L_{\rm aux}.
\]

On a smooth configuration with X=0, equation (1) gives f=0 everywhere,
so ∇f=0, the σ equation holds, and Tμν=0 identically. Thus the scalar
can vary without sourcing the metric in this branch. This is called a
stealth field; it is an exact statement about the displayed action.

For λ≠0, put Ω=exp(λσ). The ordinary continuum chain rule gives

\[
X=\frac{\Box\Omega}{\lambda\Omega}.
\]

Any smooth positive harmonic Ω on a vacuum metric consequently gives a
zero-stress scalar σ=λ⁻¹log Ω. For example, on Minkowski space,

\[
\Omega=1+\epsilon\sin(k(t-z)),\qquad |\epsilon|<1
\]

is everywhere positive and harmonic, and gives a nonconstant smooth scalar.
This example is time-dependent and is not an extremal Kerr solution.
For λ=0 the same zero-stress construction uses any harmonic σ directly.

The existence of this branch shows why the ordinary canonical-scalar
obstruction from the previous reduction test was not a universal no-go.
Whether a Kerr exterior admits the desired global, regular field must still
be proved with its actual boundary conditions.

## 4. A boundary theorem for the full scalar equation on Kerr

**Theorem B.** Fix a Kerr exterior with M>0 and |a|≤M. Let σ and f be real,
sufficiently smooth solutions of (1), invariant under both the stationary and
axial Killing fields. Suppose they extend smoothly to the future horizon,
are regular on the rotation axis, and satisfy the asymptotic conditions below.
Then f=0 and σ is constant throughout the exterior.

For λ≠0 the sufficient conditions can be stated as: Ω=exp(λσ) and Ω⁻¹ are
bounded up to the horizon; Ω→Ω∞>0; v=f/Ω² tends to zero; and

\[
\Omega-\Omega_\infty=O(r^{-1}),\quad \partial_r\Omega=O(r^{-2}),
\quad v=O(r^{-1}),\quad\partial_r v=O(r^{-2}),
\]

uniformly in angle, with the corresponding smooth angular behaviour. Bounded
radial derivatives at the horizon suffice for the flux limits below. Since the
fields are stationary and axisymmetric, converting to ingoing Kerr coordinates
does not introduce hidden time/azimuth derivatives into these conditions.

**Proof.** In c=cos θ, let

\[
\Delta=r^2-2Mr+a^2,\quad\Sigma=r^2+a^2c^2,
\quad\mathscr L u=\partial_r(\Delta\partial_ru)
                  +\partial_c((1-c^2)\partial_cu).
\]

For a stationary, axisymmetric scalar, □u=Σ⁻¹ℒu. The gradient contraction
has numerator Δuᵣ²+(1−c²)u𝚌². It is nonnegative outside the horizon even
in the ergoregion; this uses both symmetry assumptions.

First rewrite the full second equation of (1), rather than assuming X=0:

\[
\nabla_\mu[\nabla^\mu f-2f\nabla^\mu\log\Omega]
 =\boxed{\nabla_\mu[\Omega^2\nabla^\mu(f/\Omega^2)]}=0.
\]

Multiplication by v=f/Ω² and integration over
r₊+ε≤r≤R, −1≤c≤1 gives

\[
\int\Omega^2[\Delta v_r^2+(1-c^2)v_c^2],dr\,dc
 =\left[\int_{-1}^1v\Omega^2\Delta v_r\,dc\right]_{r_++\epsilon}^{R},\tag{2}
\]

with zero axis flux. The outer flux vanishes by the stated decay. The horizon
flux vanishes because Δ→0 while v, Ω and vᵣ remain bounded. This works for a
simple root or for the extremal double root Δ=(r−M)². The nonnegative integral
is therefore zero. In the connected open exterior Δ>0 and 1−c²>0, so v is
constant. Its asymptotic value is zero, hence f=0.

The first equation of (1) now gives X=0, hence □Ω=0. Multiply by
Ω−Ω∞ and integrate again:

\[
\int[\Delta\Omega_r^2+(1-c^2)\Omega_c^2],dr\,dc=0.\tag{3}
\]

The subtraction of Ω∞ is important for the infinity flux. The same boundary
conditions give (3), which forces Ω and therefore σ to be constant. ∎

For λ=0, perform the first integration directly on □f=0, obtaining f=0.
Then □σ=0 and the second integration, with σ−σ∞, gives the same conclusion.

This theorem is a restriction on stationary solutions with these boundary
conditions. It is not a decay-in-time theorem, and it does not exclude fields
that do not inherit both symmetries, source terms, nonconstant boundary data,
or singular horizon profiles.

### Explicit horizon checks on tempting alternatives

A radial harmonic function obeys ΔΩ′=C. For a nonextremal hole,

\[
\Omega=\Omega_\infty+
\frac{C}{r_+-r_-}\log\frac{r-r_+}{r-r_-}.
\]

For an extremal hole it instead contains −C/(r−M). Nonzero C violates the
regularity required above. Taking σ=λ⁻¹log Ω where Ω is positive does not
turn the divergent Ω into a smooth finite scalar at the horizon.

A time-dependent trial Ω=Ω₀+qt+C∫dr/Δ is harmonic. In ingoing time
v₊=t+∫(r²+a²)dr/Δ, choose C=q(r₊²+a²). Its remaining radial derivative is

\[
\partial_r(\Omega-qv_+)=-q\frac{r+r_+}{r-r_-}.
\]

This is regular at a subextremal future horizon, though positivity of Ω and
global boundary conditions still restrict the construction. In the extremal
limit it becomes −q(r+M)/(r−M), leaving a logarithmic divergence after
integration. Thus this particular time-linear ansatz does not supply a regular
nonconstant extremal stealth scalar. This is not a no-go for every dynamic
solution of the wave equation.

## 5. A conditional route to Kerr without inserting a Kerr angular ansatz

The integration proof has a useful generalization. Suppose an unknown stationary,
axisymmetric exterior is circular, its two-dimensional orbit-space metric is
positive definite, the scalar fields inherit both symmetries, and the analogues
of the boundary fluxes in (2)–(3) vanish. Replace diag(Δ,1−c²) by the positive
matrix √−g gᴬᴮ on the orbit space. The two integrals still force f=0 and
σ=constant. This step does not assume that the unknown metric is Kerr.

Now assume the remaining fields from receipt 192 are at a constant stationary
point of their constrained potential, the Maxwell and other matter stresses
vanish, and Λ+κW₀=0. The Einstein equation reduces to Rμν=0.
If that four-dimensional exterior also satisfies the global hypotheses of the
vacuum uniqueness theorem, its metric is Kerr. In particular,
[Amsel, Horowitz, Marolf and Roberts, Theorem 1](https://arxiv.org/html/0906.2367v3)
gives extremal Kerr for the stationary, rotating, asymptotically flat analytic
vacuum black-hole class with a single degenerate horizon.

Thus the conditional chain is now

\[
\begin{gathered}
\text{source-free perfect-square sector + symmetry + regular boundary data}\\
\Longrightarrow \sigma=\text{constant},\quad T^{\rm PS}_{\mu\nu}=0\\
\xRightarrow[\text{other vacuum conditions}]{\text{Einstein equation}}
R_{\mu\nu}=0\\
\xRightarrow{\text{global black-hole uniqueness hypotheses}}
\text{Kerr, including the extremal case}.
\end{gathered}
\]

This composes a field-equation argument with a published uniqueness theorem.
It is stronger than observing that Kerr is an available ansatz. It remains
conditional on the reduction, the source-free regime, regularity, circularity
and the required global black-hole structure. Neither the 8D cell nor its ES
projection has yet been shown to produce all those hypotheses.

Kerr uniqueness also does not fix the dimensional map of mass and angular
momentum. Recovering the Queen's dimensionless Kerr invariants would follow
once the metric is Kerr; their physical scales require that separate charge map.

## 6. The Lorentzian stability test is a material limitation

The finite positive square and the Lorentzian action are different stability
problems. In the auxiliary variables (σ,f), the derivative terms can be written

\[
\mathcal L_{\rm kin}=-\tfrac12 K_{AB}\nabla\phi^A\cdot\nabla\phi^B,
\qquad K=\begin{pmatrix}-2\lambda f&1\\1&0\end{pmatrix},
\qquad\boxed{\det K=-1.}
\]

For real f this matrix always has one positive and one negative eigenvalue.
At the constant background f=0, introduce a positive reference mass μ* to put
the fields in common units. Then q±=(μ*δσ±δf/μ*)/√2 diagonalize it:

\[
\mathcal L_{\rm kin}^{(2)}=-\tfrac12(\nabla q_+)^2
                           +\tfrac12(\nabla q_-)^2.
\]

If these are independent physical Lorentzian scalar degrees of freedom, one
has negative kinetic energy. Equivalently, around a constant source-free
background the eliminated equation is □²δσ=0, which has repeated wave roots
and permits modes proportional to t exp(iωt) at spatial wave number |k|=ω.
The receipt checks that this is annihilated by (∂ₜ²+ω²)² but not by its first
factor. This exhibits secular growth in the flat-background control; it is
not a complete perturbation analysis on Kerr.

A gravitational gauge constraint or a suitable dynamical completion could
change the physical degree-of-freedom count. Receipt 194, however, treats σ
as an independently varied scalar and does not establish such a constraint.
The coefficient identity B²=4AC does not by itself make the highest-time-
derivative scalar term degenerate. Bianchi conservation also does not remove
the extra mode by itself.

**Existing Chapter 11 mechanism checked.** Section 11.2.6 and its receipt 23
already prove preservation of positive and negative Brandt spectral sectors
under the specified linear evolution. That theorem remains valid. The subsequent
[bulk-spin continuation](BULK_SPIN_TIME_REVERSAL_2026-09-12.md) reads that source
in full and tests the interacting finite action: its exact golden-mode coupling
is nonzero, so the linear result does not by itself establish the same separation
for that nonlinear force. This finite test and the continuum kinetic calculation
are distinct results; neither silently identifies their negative directions.

Consequently the results above must not be described as a proven stable
microscopic Kerr model. They establish equilibrium selection within specified
sectors, identify an exact conditional Kerr exterior, and expose the stability
condition that a physical completion must meet.

## 7. What has advanced, and what the next bridge must do

The finite scalar action now has a proved uniform ground-state manifold, with
an exact positive Hessian for all relative modes. The source-free continuum
action has a corresponding stationary exterior theorem, and the published
uniqueness result identifies Kerr once the full vacuum and global hypotheses
are supplied. Nonconstant zero-stress configurations are possible locally or
with other boundary/symmetry data, so the canonical-radion argument was not a
universal obstruction.

To turn this into the requested 8D-parent derivation, the next work must identify
the spacetime scalar and its constraints from the parent variables, derive the
reduction and measure, and show which source-free boundary regime is selected.
That must distinguish the 15-component Brandt field from the E8 lattice stencil
and from a continuous internal-volume field. The constant Ward mode does not
by itself prove that the Lorentzian negative kinetic direction is gauge.

No Fano-to-spacetime identification or new prime-selection rule follows from
these calculations. Level 167 supplies the recomputed operator; the uniformity
argument relies on graph positivity and connectedness.

## Provenance

Primary local source: receipt 194, read in full, including its explicit model
and stability boundaries. Chapter 4's current action discussion and projection
status were checked directly. The Brandt normalization was matched to receipt
202 and the operator recomputed rather than copied from a numerical table.
The extremal uniqueness paper's full mathematical argument in §§1–3 was read.

Corpus search before derivation covered SpherePacking, Mathlib, ClassicalRH,
RiemannHypothesis and PrimeNumberTheoremAnd under Laplacian, Dirichlet,
positive-semidefinite, kernel and maximum-principle terms. The relevant
reduction is `Mathlib/Combinatorics/SimpleGraph/LapMatrix.lean`, read in full:
its quadratic-form and kernel/connectivity theorems provide the unweighted
version of Theorem A's standard graph argument. The weighted extension is
proved explicitly above and checked on B₂(167). The earlier GramWitness
factorization remains the positivity infrastructure. No claim of a preexisting
Lean proof of the new continuum theorem is made.

The JSON records source and input hashes. An initial mixed execution-scope
issue in the SymPy block was corrected by giving it a shared explicit namespace;
the final run completes all 33 checks with exact arithmetic or symbolic identities.
