### 4.5.2d Two-shell states, the $[111]$ Bloch direction, and entropy — verification addendum (2026-09-06) {#sec:two-shell-bloch-entropy}

This addendum places the two-level quantum-state proposal alongside the shell,
angle, and entropy constructions already recorded above. The earlier accounts
remain in place for comparison; this addition does not replace them. The
finite root calculation below is an exact external computation. Its linear
algebraic consequences are derived explicitly, while the identification of
these states with physical vacuum degrees of freedom remains an open step.

**An explicit two-shell construction.** Let $\Phi\subset\mathbb R^8$ be the
240 roots of $E_8$, normalized by $\|\alpha\|^2=2$, and let $R$ be the
$4\times8$ matrix in Eq. \eqref{eq:elser-sloane-rotation-matrix}, using the
coordinate convention of `sage/42_e8_even_norms_sign_change.sage`. Write
$\varphi=(1+\sqrt5)/2$ for the golden ratio. Exact arithmetic in
$\mathbb Q(\sqrt5)$ gives

$$RR^{\mathsf T}=(5+\sqrt5)I_4,\qquad
\|R\alpha\|^2\in\{4,4\varphi^2\},\qquad
|S_0|=|S_1|=120,
\label{eq:two-shell-exact-partition}$$

where $S_0$ and $S_1$ are the root subsets with the respective projected
squared norms. Set $Q=R/\sqrt{5+\sqrt5}$ and $P=Q^{\mathsf T}Q$. Then
$QQ^{\mathsf T}=I_4$ and $P$ is an orthogonal rank-four projector on
$\mathbb R^8$. For a norm-two root,

$$\|P\alpha\|^2=\|Q\alpha\|^2
=1\mp\frac1{\sqrt5},\qquad
\|(I_8-P)\alpha\|^2=1\pm\frac1{\sqrt5}.
\label{eq:two-shell-block-norms}$$

The upper signs apply to $S_0$. Thus this normalization preserves the metric
on the selected four-dimensional subspace; it does not make the map from
eight to four dimensions preserve every angle or distance. The raw projected
norms $4$ and $4\varphi^2$ measure the images of particular roots. They are
different quantities from the eigenvalues $0$ and $5+\sqrt5$ of
$R^{\mathsf T}R$.

There are two possible state constructions to keep distinct. Splitting a
single normalized root into the parallel and perpendicular blocks gives
block weights $(1\mp1/\sqrt5)/2$. To interpret the block label as a qubit
subsystem requires an identification of the internal four-dimensional spaces;
the reduced label state can be mixed, with coherence determined by their
internal overlap. A different construction uses the two 120-element sets as
supports in the root-indexed Hilbert space $\mathcal H=\mathbb C^{\Phi}$:

$$|0\rangle=\frac1{\sqrt{120}}\sum_{\alpha\in S_0}|\alpha\rangle,
\qquad
|1\rangle=\frac1{\sqrt{120}}\sum_{\alpha\in S_1}|\alpha\rangle.
\label{eq:two-shell-indicator-states}$$

These two states are orthonormal because the supports are disjoint. Their
span is a precise candidate two-state space. Specifying or preparing a
coherent superposition within it is an additional dynamical question.

**The adjacency supplies a testable operator.** Define $A_{\alpha\beta}=1$
when the original roots satisfy $\alpha\cdot\beta=1$, and zero otherwise.
The exact root enumeration finds, for every root, 32 neighbours in its own
shell and 24 in the other. These constant block row sums imply that the span
in Eq. \eqref{eq:two-shell-indicator-states} is invariant under $A$, with

$$A_{\mathrm{shell}}=
\begin{pmatrix}32&24\\24&32\end{pmatrix}
=32I_2+24\sigma_x,
\qquad
A_{\mathrm{shell}}|\pm\rangle=(32\pm24)|\pm\rangle,
\quad |\pm\rangle=\frac{|0\rangle\pm|1\rangle}{\sqrt2}.
\label{eq:two-shell-adjacency-quotient}$$

This calculation provides an inter-shell coupling and an invariant space.
Its two eigenstates have equal shell populations. Interpreting $A$, its graph
Laplacian, or another function of it as a physical Hamiltonian requires a
specified dynamical model. A map relating this 240-root operator to
$B_2(167)$ has not been established by this calculation.

The following comparison preserves the quantities already recorded in the
chapter and makes the counting conventions available for review.

| Item | Earlier account retained above | Explicit-$R$ audit added here |
|---|---|---|
| Shell populations | Five counts $24,24,144,24,24$ in Eq. \eqref{eq:elser-sloane-shells}; two 120-root shells in §4.5.2b | Two classes $120,120$ defined by the two values of $\|R\alpha\|^2$; comparison with the five-class construction remains to be made |
| Intra-shell undirected edges | $1920$ in each shell | $120\cdot32/2=1920$ in each shell |
| Cross-shell undirected edges | Both $1440$ and $2880$ occur in §4.5.2b | $120\cdot24=2880$, counting from one shell only |
| Total undirected edges | $6720$ | $240\cdot56/2=6720$ |
| Two-state interpretation | Geometric and physical shell-sector readings | Orthonormal indicators and the invariant adjacency restriction in Eq. \eqref{eq:two-shell-adjacency-quotient} |

For the cross-shell comparison, the saved script
`sage/33_shell_structure_per_node.sage` applies a factor of $1/2$ after
summing incidences from only one shell. The audit above retains those
incidences once each. This records how the two values arise without changing
either earlier passage. Likewise, the current Lean file
`Framework/Cascade/ElserSloaneShells.lean` proves arithmetic about its defined
five-entry list; it does not yet supply a geometric equivalence between that
list and the explicit-$R$ partition.

**The $[111]$ state uses the spinor half-angle.** In the shell basis of
Eq. \eqref{eq:two-shell-indicator-states}, write

$$|\psi\rangle=\cos\frac\theta2\,|0\rangle
+e^{i\chi}\sin\frac\theta2\,|1\rangle,
\qquad
\boldsymbol n=(\sin\theta\cos\chi,\sin\theta\sin\chi,\cos\theta).
\label{eq:two-shell-bloch-state}$$

Here $\chi$ denotes the azimuthal phase, reserving $\varphi$ for the golden
ratio. With the computational $z$ axis and an $x,y$ phase frame fixed, the
Bloch direction $\boldsymbol n=(1,1,1)/\sqrt3$ has
$\theta=\arccos(1/\sqrt3)\simeq54.7356^\circ$ and $\chi=\pi/4$. Therefore

$$|\psi_{111}\rangle=
\sqrt{\frac{1+1/\sqrt3}{2}}\,|0\rangle
+e^{i\pi/4}\sqrt{\frac{1-1/\sqrt3}{2}}\,|1\rangle,
\qquad
\frac{p_0}{p_1}=2+\sqrt3,
\label{eq:two-shell-111-spinor}$$

with $p_0\simeq0.788675$ and $p_1\simeq0.211325$. The spinor angle is
$\theta/2\simeq27.3678^\circ$. The geometric squared direction cosine
$1/3$ and its complement $2/3$ are distinct from these measurement
probabilities. For comparison, the angle between $[111]$ and $[110]$ is
$\arccos\sqrt{2/3}\simeq35.2644^\circ$, while the tetrahedral angle has
cosine $-1/3$ and equals twice the magic polar angle.

This identifies the state associated with a chosen $[111]$ Bloch direction;
it leaves open whether the physical shell operator selects that direction.
For a general Hermitian restriction,

$$H_{\mathrm{eff}}=\begin{pmatrix}a&c\\\overline c&d\end{pmatrix}
=\frac{a+d}{2}I_2+\boldsymbol b\cdot\boldsymbol\sigma,
\qquad
\boldsymbol b=(\operatorname{Re}c,-\operatorname{Im}c,(a-d)/2).
\label{eq:two-shell-hamiltonian-axis}$$

When $\boldsymbol b\ne0$, its eigenstate Bloch vectors are
$\pm\boldsymbol b/\|\boldsymbol b\|$. Their squared $z$ component is $1/3$
precisely when

$$2|c|^2=(a-d)^2.
\label{eq:two-shell-magic-axis-test}$$

The hemisphere and azimuth require the corresponding signs and phase frame.
For the adjacency restriction, $a=d=32$ and $c=24$, so its eigenstates lie
on the Bloch equator. A diagonal shell energy or a different operator would
have to provide the bias required by Eq. \eqref{eq:two-shell-magic-axis-test}.
The radial observable $D=\operatorname{diag}(4,4\varphi^2)$ is available,
but choosing a combination such as $gA_{\mathrm{shell}}+\delta D$ introduces
dynamical coefficients that this root enumeration does not determine.
Also, rephasing one basis state changes the phase of $c$; a lone off-diagonal
phase cannot identify a physical spatial azimuth without a phase reference.

The sphere-packing magic function and the angular condition furnish
different inputs to this test. Viazovska's construction is radial
[@viazovska2016]; the vendored statement
`SpherePacking/Dim8/MagicFunction/g/CohnElkies/Defs.lean` expresses
$g(x)=g_{\mathrm{radial}}(\|x\|^2)$. A radial function alone does not single
out $[111]$. The projected geometry, a measurement, or an operator must
supply that direction. The exact direction-cosine identities are available
in `Framework/Substrate/SpinAxisTimeGeometry.lean`, while
`ClassicalRH/WickMagicGap.lean` distinguishes the golden parameter
$\tan\theta_{\mathrm W}=\varphi$ from the magic-angle value
$\tan\theta=\sqrt2$.

**Entropy and chemical-potential comparisons.** The coherent state
$\rho=|\psi_{111}\rangle\langle\psi_{111}|$ is pure, so its von Neumann
entropy is zero. Dephasing in the fixed shell basis produces
$\rho_{\mathrm{diag}}=\operatorname{diag}(p_0,p_1)$, with

$$S(\rho_{\mathrm{diag}})=-p_0\log p_0-p_1\log p_1
\simeq0.5157067365\quad\text{nats}.
\label{eq:two-shell-dephased-entropy}$$

This is the entropy after a specified loss of coherence. A unitary rotation
of the pure state leaves its von Neumann entropy zero. An entropy-flow
interpretation therefore needs a defined mixed-state evolution,
coarse-graining, nonselective measurement with its outcome discarded, or
coupling to an environment.

For two nondegenerate levels in a grand-canonical Gibbs model, let $E_i$
and $N_i$ be their energy and charge, and let $\beta$ and $\mu$ be the real
inverse temperature and chemical potential. The population ratio satisfies

$$\frac{p_0}{p_1}=
\exp\!\left(\beta[(E_1-E_0)-\mu(N_1-N_0)]\right).
\label{eq:two-shell-gibbs-ratio}$$

Matching the diagonal populations in Eq. \eqref{eq:two-shell-111-spinor}
would require
$\beta[(E_1-E_0)-\mu(N_1-N_0)]=\log(2+\sqrt3)$.
For shell totals with degeneracies $g_0,g_1$, the ratio gains $g_0/g_1$ and
the required bias becomes $\log(2+\sqrt3)-\log(g_0/g_1)$; equal
120-fold degeneracies cancel. At finite temperature, the nondegenerate Gibbs density matrix is mixed.
This comparison matches populations and does not produce the coherent
relative phase $e^{i\pi/4}$.

The imaginary chemical potentials in the arithmetic twisted traces of
Hartnoll and Yang [@hartnoll2025] encode phases and require a separate
comparison with this real Gibbs bias. A further entropy variable already
used in the finite graph route is the reverse relative entropy
$\mathcal R(f)=-\sum_i\pi_i\log f_i$, for stationary probability weights
$\pi_i>0$ and a positive density normalized by
$\sum_i\pi_i f_i=1$. Its density derivative per unit stationary weight is
$-1/f_i$. For a fixed reversible generator with symmetric nonnegative
conductances and evolution
$\dot f_i=\pi_i^{-1}\sum_jc_{ij}(f_j-f_i)$, its dissipation is

$$\frac{d\mathcal R}{dt}
=-\frac12\sum_{i,j}c_{ij}
\frac{(f_i-f_j)^2}{f_if_j}
=-\frac12\sum_{i,j}c_{ij}f_if_j
\left(-\frac1{f_i}+\frac1{f_j}\right)^2\le0.
\label{eq:two-shell-reverse-entropy-dissipation}$$

The second expression suggests an entropy-gradient chemical-potential
interpretation. It is an algebraic rewrite, distinct from the imaginary
arithmetic potential and from a derived thermodynamic energy. The existing
`RHClose/GraphRelativeEntropy.lean` and `RHClose/BrandtGraphEntropy.lean`
certify finite graph entropy results under their stated hypotheses; the new
shell partition, qubit construction, and this chemical-potential rewrite
still require their own Lean statements. A varying stationary measure, as
may arise in a geometric flow, contributes additional derivative terms.
Thus the Ricci-flow and UV/IR entropy interpretations in §4.6 can be tested
against these formulas once their evolving measure and generator are fixed.

**Verification record and remaining bridge.** The exact enumeration and
its root-data cross-check are saved as
[`September06E8TwoShellAudit.json`](../16_riemann_hypothesis/lean_rh_final/RHClose/verification/September06E8TwoShellAudit.json)
and
[`September06E8TwoShellRootCheck.json`](../16_riemann_hypothesis/lean_rh_final/RHClose/verification/September06E8TwoShellRootCheck.json).
The first records all roots, the projection convention, and exact arithmetic
results; the second independently checks the integer-coordinate roots and
adjacency counts. *[computation]* applies to those finite results. The
displayed qubit, operator, and entropy formulas are mathematical derivations
to be formalized, rather than a claim of a new Lean-certified shell theorem.
The proposed vacuum, spacetime, and shell-state identifications remain
*[identification]*. Connecting them to RH requires a defined transfer to the
zeta/xi problem and the requisite uniform positivity statement; finite shell
counts and finite entropy dissipation do not yet supply that bridge.

