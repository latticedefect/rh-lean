# OpenAI Navier–Stokes result and the thesis: relation, audit, and a testable bridge

Date: 2026-09-08

## Executive result

OpenAI’s new result is genuinely related to the thesis at the level of nonlinear concentration, shear-amplified oscillation, and bounded-energy velocity blowup. It does **not** validate the thesis’s existing claim that a finite FCC harmonic cap forces three-dimensional Navier–Stokes blowup, nor does it support the proposed replacement of three-dimensional Navier–Stokes by a smooth 24-dimensional Leech-lattice analogue.

The strongest new bridge is more specific:

1. OpenAI constructs a three-dimensional incompressible vortex whose active region spirals inward and stretches axially.
2. The construction uses rapidly oscillating pulses whose linear mean can cancel while their quadratic covariance produces a controlled momentum flux.
3. The thesis already identifies energy with flip rate, electromagnetism with transverse shear, propagation along the FCC screw axis with precession, and hidden dimensions with phase-like phason coordinates.
4. These pieces can be combined as a **spiraling involution**: a fast order-two flip carried by a continuously winding phase. The flip-odd field can average to zero while the flip-even quadratic stress survives.
5. On the actual four-cell golden Brandt sector, the flip rate is an exact chiral mass: it opens a computable spectral gap. Independent phases can raise the covariance rank, but unequal flip rates break the exact chiral lock.
6. The exact exit map has two \(W\)-even channels. Two independent phases activate both, but so does a single phase with the two exchanged pairs in quadrature; phase count, phase quadrature, and output-channel rank are therefore distinct notions.

That is a concrete mathematical analogy to the pulse-stress mechanism. It is still only a candidate bridge until an operator, continuum map, and Navier–Stokes residual are constructed.

There is also a significant internal correction to make. The current “six blocked modes” argument in Chapter 9 is not established by the cited computation or Lean file:

- the character table used by the thesis makes the four \(A_{2u}\) modes **even**, not odd, under \(\sigma_d\);
- the FCC Voronoi faces are offset planes parallel to the central \(\{110\}\) reflection planes, so oddness across a central mirror does not force a field to vanish on an offset face;
- the Lean theorem named blocked_modes proves only the arithmetic identity \(7=6+1\);
- no propagation operator, boundary-value problem, or six-dimensional kernel is defined.

Accordingly, the Chapter 13 Navier–Stokes paragraph should remain identification-grade and its present \(l_{\max}=11+7\) explanation should not be presented as a proof mechanism.

## 1. What OpenAI actually proved

Primary sources:

- [OpenAI announcement](https://openai.com/index/navier-stokes-solution/)
- [Analytical paper, Finite time blowup for Navier–Stokes](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf)
- [Analytical paper, Finite time blowup for the Euler equation](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf)
- [Lean formalization repository](https://github.com/openai/NavierStokesAndEuler)
- [Official Clay problem statement](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf)

For every viscosity \(\nu>0\), OpenAI proves the breakdown alternatives (C) and (D) in the official Clay formulation:

- on \(\mathbb R^3\), there are smooth rapidly decaying initial data and forcing for which no global smooth solution with uniformly bounded kinetic energy exists;
- on \(\mathbb R^3/\mathbb Z^3\), there are smooth periodic initial data and forcing for which no global smooth solution exists.

The headline construction is stronger in useful ways: the initial fluid may be taken at rest, the applied force is smooth, the singularity forms in finite time, and the kinetic energy stays bounded. The mechanism is a vortex with inward spiral motion and axial elongation. The velocity becomes unbounded even though the fast region occupies a shrinking volume.

This is a **forced** Navier–Stokes blowup result. That is enough for official alternatives (C) and (D), because those alternatives permit a smooth force. It is not a proof of blowup for the unforced Navier–Stokes equation. The companion Euler result is unforced, but Euler has zero viscosity and is a different equation.

### 1.1 Scaling anatomy

Writing \(\tau=1-t\), the paper uses an anisotropic self-similar core with approximate scales

\[
\ell_r \sim \tau^{1/2},
\qquad
\ell_z \sim \tau^{1/2-h},
\qquad
0<h<1/100.
\]

The angular and axial velocities scale roughly as

\[
u_\theta,u_z\sim\tau^{-1/2-h},
\]

while the radial component is of order \(\tau^{-1/2}\). The core volume therefore collapses fast enough that its energy scales approximately as

\[
E_{\rm core}\sim \tau^{1/2-3h}\longrightarrow0,
\]

even while the pointwise velocity diverges. The important structural fact is therefore not “energy becomes infinite.” It is **concentration of an unbounded amplitude into a vanishing region while total energy remains controlled**.

The exponent \(1/2\) comes from parabolic viscous scaling. It should not be identified with an unrelated framework occurrence of \(1/2\) without an operator-level derivation. Chapter 4 already warns against treating repeated numerical halves as physical bridges.

### 1.2 The oscillatory stress mechanism

The singular similarity profile by itself leaves a singular residual. The proof introduces localized, rapidly oscillating pulse families. Shear amplifies these waves, and their quadratic products generate selected radial and axial momentum fluxes. Those averaged quadratic fluxes cancel the bad residual to successive orders, leaving a smooth external force. Localization and a heat-flow exterior produce the required spatial support and regularity.

The formal repository makes this structure visible in its names and interfaces: primary pulses, phase constructions, pulse covariances, axisymmetric residuals, shear estimates, oscillatory pressures, and signed stress primitives are all explicit proof components.

This matters for the thesis because a flip symmetry naturally distinguishes:

- a flip-odd, rapidly oscillating field, which can have zero mean;
- a flip-even quadratic covariance, which can remain nonzero and act as an effective stress.

That is the most technically meaningful point of contact found in this audit.

### 1.3 Lean status checked in this audit

The public repository was inspected at commit

\[
\texttt{8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538}.
\]

The Navier–Stokes and Euler directories contain 2,482 Lean files and about 615,802 lines. A source scan found no uses of sorry, admit, or a custom axiom declaration in those directories. The project metadata reports zero sorries and the standard axioms propext, Classical.choice, and Quot.sound. Its main comparator declarations directly state alternatives (C) and (D).

This is strong formal evidence, but this audit did **not** rebuild 615,000 lines locally and is not an independent peer review of the mathematics. The repository itself labels its review status “self-assessed.”

## 2. What the thesis currently says

The canonical statement is [Chapter 13 §13.4](13_engagements_open_conclusions/chapter.md#sec:navier-stokes-monster). It explicitly labels the claim a structural reading, not a rigorous proof:

> 3D FCC cannot hold smooth Navier–Stokes (\(l_{\max}=11+7\) blocked), while a smooth analogue lives in the rootless 24D Leech lattice.

The longer source is [fresh_start/47](../fresh_start/47_navier_stokes_lives_in_24d_photon_is_the_evidence_2026-05-25.md). It proposes:

- \(144=(l_{\max}+1)^2\), hence \(l_{\max}=11\);
- nonlinear cascade reaches the finite cap;
- six cubic \(A_2\) modes plus one \([111]\) time mode are blocked;
- generic three-dimensional blowup follows;
- a 24D Leech analogue is globally smooth;
- the photon is evidence because its linear \(T_{1u}\) mode does not cascade.

That source also honestly states that it provides no explicit blowup solution, no Leech Navier–Stokes equation, and no projection theorem. The short canonical paragraph retains the correct identification label but compresses away most of those limitations.

The companion script [151_navier_stokes_leech_photon.py](../fresh_derivation/30_dimensional_reduction/151_navier_stokes_leech_photon.py) checks numerical identities and prints the proposed interpretation. It does not solve or simulate Navier–Stokes, calculate a nonlinear residual, construct a stress tensor, or establish a regularity estimate.

## 3. Relationship matrix

| Topic | OpenAI result | Thesis | Assessment |
|---|---|---|---|
| Physical dimension | \(3\) | FCC \(3\)D shadow; proposed smooth \(24\)D analogue | The blowup occurs in ordinary \(3\)D; no Leech geometry is used |
| Geometry | axisymmetric inward spiral with axial stretching | \([111]\) screw/precession, jitterbug shear/compression | Real qualitative resemblance, not yet a map |
| Blowup | forced finite-time \(L^\infty\) velocity blowup | finite harmonic-cap cascade proposed | Same outcome word, different demonstrated mechanism |
| Energy | bounded globally; shrinking core energy can vanish | finite walk/flip budget | Useful concentration analogy |
| High frequency | oscillatory pulses and phase frames | flip rate is energy; higher rungs/hidden phasons | Promising synthetic-phase bridge |
| Nonlinearity | quadratic advection creates effective stress | walk cascades and shear response | Candidate bridge only after continuum operator is specified |
| Cutoff | arbitrarily fine continuum scales near \(t=1\) | fixed \(l_{\max}=11\) cap | Direct tension: the OpenAI proof does not hit a finite angular cap |
| Formal proof | large no-sorry Lean formalization of C and D | Lean arithmetic receipts around 7, 11, 144, 196560 | Formal scopes are radically different |
| Forcing | smooth external force is essential to the stated NS theorem | existing prose mostly discusses unforced regularity | Thesis problem statement needs correction |
| 24D regularity | no claim | Leech rootlessness proposed to imply smoothness | Unsupported; continuum NS becomes more supercritical in higher dimension |

## 4. The strongest genuine overlap

### 4.1 Bounded-energy concentration

The OpenAI solution makes pointwise speed diverge while its active volume shrinks. This is compatible with finite total energy because an integral norm and a supremum norm measure different things.

The thesis’s fixed walk budget can be read in an analogous but weaker way: a conserved or bounded global budget does not prevent a local rate from concentrating. This is a helpful correction to any intuition that a finite flip budget automatically guarantees pointwise smoothness.

It does not show that the Brandt model produces a continuum singularity. A finite-dimensional system with smooth bounded coefficients does not acquire a finite-time blowup merely from having a finite number of modes. A continuum limit, an unbounded operator, or a singular scale cascade must be supplied.

### 4.2 Shear plus fast phase

Chapter 6 gives three ingredients:

- electromagnetism is a transverse shear mode;
- energy is a flip rate;
- the FCC ABC stacking produces precession about \([111]\).

Chapter 4 identifies the hidden sector with cut-and-project phason coordinates. Chapter 11 supplies an order-two Atkin–Lehner operator and an antiunitary candidate that reverses the parameter of the finite unitary evolution.

OpenAI supplies the missing comparison target: a concrete shear-driven, high-frequency construction where quadratic pulse covariance generates the stress required to maintain the singular profile.

The resemblance is therefore not “OpenAI proved the FCC cap.” It is:

\[
\text{fast phase}+\text{shear amplification}+
\text{quadratic even stress}
\quad\longrightarrow\quad
\text{controlled concentration}.
\]

That pattern can be tested.

## 5. A spiraling involution

### 5.1 Exact geometric definition

In cylindrical coordinates \((r,\theta,z)\), let

\[
R_\phi(r,\theta,z)=(r,\theta+\phi,z)
\]

be rotation about the axis, and let

\[
J_0(r,\theta,z)=(r,-\theta,z)
\]

be reflection in a meridional plane. Define

\[
J_\phi=R_\phi J_0R_{-\phi}.
\]

Then

\[
J_\phi(r,\theta,z)=(r,2\phi-\theta,z),
\qquad
J_\phi^2=I.
\]

Now let the reflection angle wind:

\[
\phi(z,t)=kz-\omega t.
\]

At every \((z,t)\), \(J_{\phi(z,t)}\) remains an exact involution, but its fixed meridional plane rotates with \(z\) and \(t\). The fixed geometry is helical. This is a precise meaning of **spiraling involution**: not an order-two map whose repeated application alone traces an ever-growing spiral, but a family of order-two mirrors whose axis winds through a continuous phase.

The algebra is

\[
J_0R_\phi J_0=R_{-\phi},
\]

so rotations and the flip generate

\[
O(2)\cong U(1)\rtimes\mathbb Z_2.
\]

This is the smallest algebra containing both continuous precession and an involutive reversal.

### 5.2 Flip rate and effective dimension

The flip phase may be promoted to a coordinate:

\[
\varphi=\omega t\pmod{2\pi},
\qquad
U=U(x,\varphi).
\]

This lifts a time-periodic three-dimensional system to a static problem on

\[
\mathbb R^3\times S^1.
\]

In that precise synthetic sense, the flip supplies an additional phase dimension. But a larger value of \(\omega\) means faster winding around the **same** circle; it does not by itself create another independent dimension.

The dimension rises when there are more independent phases:

\[
(\varphi_1,\ldots,\varphi_m)\in\mathbb T^m
\quad\Longrightarrow\quad
D_{\rm eff}=3+m.
\]

Thus “high frequency is higher \(D\)” becomes mathematically defensible only after specifying one of two maps:

1. a rung map \(D=D(\omega)\) imposed by the framework; or
2. a count of independent incommensurate flip phases whose phase torus has dimension \(m\).

The second is standard and testable. It also matches the thesis’s cut-and-project/phason language better than treating frequency magnitude itself as spatial dimension.

The corpus already contains this distinction in [the time-quasicrystal connection notes](../fresh_derivation/610_time_crystal_connections/DEEPER_CONNECTIONS.md): a quasiperiodic drive is lifted to a periodic problem in one more phase coordinate. That supports the phase-dimension reading, but not a direct identification of larger \(\omega\) with larger spatial \(D\).

There is also a direct tension with the current canonical assignment. Chapter 4 calls the modes above the one-flip threshold “super-flip” and assigns them to \(d=16\), while assigning the lower-frequency “sub-flip” modes to the \(d=24\) Leech rung. That is not a monotone rule in which higher frequency means higher \(D\); it orders this pair the other way. Chapter 13 separately associates high-frequency phases with integer scaling dimensions, but labels the dimensional reading an identification, and its corrected 2026-09-08 audit retracts the earlier integer-dimension collapse mechanism. The proposed frequency–dimension law is therefore a new hypothesis that would revise or replace existing rung language, not something already derived in the thesis.

### 5.3 Why the involution is relevant to OpenAI’s pulse stress

Let a fast perturbation have the form

\[
u^\varepsilon(x,t)=A(x,t)\,q\!\left(\frac{\phi(x,t)}{\varepsilon}\right),
\qquad
\varepsilon\sim\omega^{-1}.
\]

Suppose a half-period flip sends \(q\mapsto-q\). Then the phase average can obey

\[
\langle u^\varepsilon\rangle_\phi=0,
\]

while

\[
\left\langle
u^\varepsilon\otimes u^\varepsilon
\right\rangle_\phi
=
A^2\langle q\otimes q\rangle_\phi
\ne0.
\]

The linear oscillation disappears, but the quadratic momentum flux survives because it is even under the involution. Its divergence acts as an effective Reynolds stress:

\[
\nabla\cdot
\left\langle u^\varepsilon\otimes u^\varepsilon\right\rangle_\phi.
\]

This is structurally close to OpenAI’s use of oscillatory pulse covariances to create selected mean momentum fluxes. It gives the thesis a much better point of entry than the finite \(l=11\) cap:

> The flip is not the singularity. The fast flip supplies a phase-odd carrier; nonlinear advection squares it into a phase-even stress that can sustain or cancel a concentrating residual.

### 5.4 Discrete Brandt version

The finite model already has:

- a Hamiltonian candidate \(H=3I-B_2(167)\);
- an Atkin–Lehner involution \(W\) with \(W^2=I\);
- a checked commutator \([W,H]=0\);
- an antiunitary candidate \(\Theta=W\mathcal K\) that reverses the parameter of unitary evolution;
- a position observable that does not commute with the flip-rate operator.

However, \([W,H]=0\) means conjugating \(W\) by the \(H\)-flow gives no spiral:

\[
e^{i\phi H}We^{-i\phi H}=W.
\]

To construct a nontrivial spiraling involution on the Brandt space, one needs another generator \(Q\) satisfying

\[
WQW=-Q.
\]

Then

\[
J_\phi=e^{i\phi Q}We^{-i\phi Q}
\]

is an involution with a rotating eigenspace. A localized position/chirality operator is a more plausible \(Q\) candidate than \(H\), precisely because it need not commute with \(W\) or \(B_2\).

The bare algebraic existence of such generators is automatic. In a basis where

\[
W=\begin{pmatrix}I_{13}&0\\0&-I_2\end{pmatrix},
\]

every real self-adjoint anticommuting generator has the form

\[
Q=
\begin{pmatrix}
0&A\\
A^{\mathsf T}&0
\end{pmatrix},
\qquad A\in\mathbb R^{13\times2}.
\]

Thus there is a 26-parameter real family of algebraic spiral generators. Before inspecting the actual graph, the hard question was not whether a \(Q\) exists, but whether the finite dynamics select one with physical locality, the correct positive-sector behavior, and the stress geometry required by the PDE.

This yields a finite, exact research question:

> Is there a graph-selected \(Q\) in the 26-parameter anticommuting family, and does its rotated flip covariance have the radial/axial sign cone needed by the OpenAI pulse construction?

Section 5.5 answers the finite selection part: the active graph selects \(Q\) uniquely up to global sign. The radial/axial stress identification remains open. Even a complete positive answer would not by itself prove Navier–Stokes blowup; it would establish a genuine algebraic bridge instead of a numerical analogy.

### 5.5 Exact construction on the actual \(15\times15\) matrix

The follow-up receipt [173_spiraling_involution_brandt.sage](11_qm_brandt_arithmetic/sage/173_spiraling_involution_brandt.sage) reconstructs the matrices directly in Sage and writes its machine-readable output to [receipt 173 JSON](11_qm_brandt_arithmetic/sage/_out/173_spiraling_involution_brandt.json).

The actual level-prime involution is especially simple. In the returned zero-based Brandt basis it fixes eleven cells and exchanges two pairs:

\[
4\longleftrightarrow6,
\qquad
7\longleftrightarrow8.
\]

These four cells are exactly the support of the two-dimensional \(W\)-odd sector. With

\[
d_1=e_4-e_6,\qquad d_2=e_7-e_8,
\]

the Hecke operator restricts to

\[
B_{\rm odd}=
\begin{pmatrix}
0&-1\\
-1&-1
\end{pmatrix},
\qquad
\det(xI-B_{\rm odd})=x^2+x-1.
\]

Thus the \(W\)-odd sector is exactly the golden quadratic sector, not merely a dimension match.

This does **not** merge every involution already discussed in the thesis. The earlier [two-Wick-faces receipt](11_qm_brandt_arithmetic/sage/_out/89_two_wick_faces_disjoint_support.txt) shows that the corner operation \(\eta\mapsto i\eta\) and golden-field conjugation \(\sqrt5\mapsto-\sqrt5\) have disjoint support and are not one involution. The present construction phase-dresses the level-prime sheet swap on the golden support; it does not identify those two Wick faces.

The induced graph on the four cells is the connected path

\[
4-8-7-6.
\]

The involution \(W\) reverses this path. Its adjacency characteristic polynomial is

\[
x^4-3x^2+1,
\]

so the isolated four-cell spectrum is

\[
\{\varphi,\varphi^{-1},-\varphi^{-1},-\varphi\}.
\]

The path is bipartite. Its alternating sign coloring is unique up to an overall reversal, and that coloring selects the chirality operator \(Q\) below. Thus the relative signs between the two swapped pairs are fixed by the actual graph; only \(Q\leftrightarrow-Q\) remains free.

There is therefore a minimal local chirality operator

\[
Q=\operatorname{diag}(0,0,0,0,1,0,-1,1,-1,0,0,0,0,0,0).
\]

It satisfies, exactly,

\[
WQW=-Q,\qquad Q^\sharp=Q,\qquad Q^2=P_{\{4,6,7,8\}},
\]

where \(\sharp\) is the adjoint in the positive Brandt stationary metric. It exchanges the odd differences with their local even partners:

\[
Q(e_4-e_6)=e_4+e_6,
\qquad
Q(e_7-e_8)=e_7+e_8.
\]

Inside the active path it is an exact chiral symmetry:

\[
P\{B,Q\}P=0.
\]

The two parity sectors have blocks

\[
B_{\rm odd}=
\begin{pmatrix}0&-1\\-1&-1\end{pmatrix},
\qquad
B_{\rm even,local}=
\begin{pmatrix}0&1\\1&1\end{pmatrix},
\]

and \(Q\) exchanges them while reversing the eigenvalue.

There is a useful localization consequence. The odd differences have zero exit coupling:

\[
(I-P)B\,\operatorname{span}\{e_4-e_6,e_7-e_8\}=0.
\]

Their amplitudes cancel at the shared external neighbours, making the golden modes compact “dark” states on the four-cell path. The even sums have exit-coupling rank \(2\), making them “bright” partners. The chirality operator therefore converts an exactly trapped difference into a propagating sum:

\[
\text{dark, \(W\)-odd golden mode}
\xrightarrow{\;Q\;}
\text{bright, \(W\)-even exit channel}.
\]

“Dark” and “bright” are physical language for an exact finite cancellation statement; they do not yet identify a photon or a fluid velocity.

There is nevertheless an exact photon-to-golden coupling. Let \(\mathbf1\) be the all-ones Perron vector, so that

\[
B\mathbf1=3\mathbf1.
\]

Then the graph-selected chirality gives

\[
\boxed{Q\mathbf1=d_1+d_2},
\]

which lies entirely in the two-dimensional golden \(W\)-odd sector. Since \(\mathbf1\) is \(W\)-even, its positive-metric first-order shift vanishes. Exact perturbation theory for \(H_\omega=3I-B-\omega Q\) gives the photon branch

\[
\lambda_\gamma(\omega)
=-\frac{60}{913}\omega^2+O(\omega^4).
\]

This is an operator-level bridge between the thesis’s photon and golden sectors: the flip does not identify them, but it couples the photon directly into the golden odd channel. It remains a finite Brandt statement, not a claim that a Maxwell photon is a fluid mode.

On either exchanged pair, the spiraling involution has Laurent-polynomial block

\[
J_\phi=
\begin{pmatrix}
0&z^2\\
z^{-2}&0
\end{pmatrix},
\qquad z=e^{i\phi},
\qquad J_\phi^2=I.
\]

This is an exact finite realization of the geometric construction in §5.1.

The twist is dynamically nontrivial:

\[
\operatorname{rank}[B,Q]=4,
\qquad
\operatorname{Tr}\bigl([B,Q]^\sharp[B,Q]\bigr)=36.
\]

Moreover, the coupling from the four active cells to the eleven \(W\)-fixed cells has rank \(2\). The local phase twist therefore does not merely rotate inside an isolated golden doublet: through \(B_2(167)\), it opens two independent channels to the rest of the graph.

Cross-referencing [the earlier exact-curvature receipt](11_qm_brandt_arithmetic/sage/_out/122_exact_curvatures_and_fixed_point_lemmas.txt) adds another structural fact. The middle edge \((7,8)\) has initial Ollivier curvature \(+1/3\) and is removed by the recorded normalized Ricci surgery, whereas the two outer active edges \((4,8)\) and \((6,7)\) have curvature \(-1/3\) and survive. Removing the central edge splits the active path into two dimers exchanged by \(W\). This is a striking finite “seam opening,” but the global flow also removes other edges and is not selected solely by initial curvature, so it should not yet be identified with vortex stretching or Navier–Stokes blowup.

#### Exact flip-rate hierarchy

Let

\[
R_\phi=e^{i\phi Q},
\qquad
B_\phi=R_\phi B R_\phi^{-1}.
\]

At any fixed value of \(\phi\), this is a similarity transform. Consequently

\[
\det(xI-B_\phi)=\det(xI-B)
\]

exactly. A static spiral changes phases and local amplitudes, but it cannot change the eigenvalues, determinant, traces of powers, or any other similarity invariant. Therefore a new energy scale must come from the time derivative of the phase, a defect or holonomy, coupling to another sector, or nonlinear averaging. The receipt checks this isospectrality over the Laurent-polynomial ring, not merely at sampled angles.

If \(q_i\in\{-1,0,+1\}\) is the \(i\)-th diagonal entry of \(Q\), then every hopping acquires the exact phase

\[
(B_\phi)_{ij}
=
e^{i\phi(q_i-q_j)}B_{ij}.
\]

For \(\phi(t)=\omega t\), the actual graph divides into three frequency classes:

- the fixed-to-fixed bulk has \(|q_i-q_j|=0\) and is static;
- six active-to-fixed exit edges have \(|q_i-q_j|=1\) and wind at \(\omega\);
- the three edges of the active \(P_4\) path have \(|q_i-q_j|=2\) and wind at \(2\omega\).

Thus the doubled internal rate and single boundary rate are produced by the exact matrix and the graph-selected chirality, not inserted as separate numerical labels. The positive-metric commutator norm decomposes accordingly:

\[
\operatorname{Tr}\bigl([B,Q]^\sharp[B,Q]\bigr)
=
\underbrace{3\cdot2\cdot2^2}_{24\text{ from internal directed hops}}
+
\underbrace{6\cdot2\cdot1^2}_{12\text{ from boundary directed hops}}
=36.
\]

The edge counts \(3\) and \(6\) coincide with existing framework integers \(n_c\) and \(Z_B\), but that physical reading is not needed for the exact result and is not assigned here.

In the rotating frame, a time-dependent phase also contributes directly to the generator. If \(H=3I-B\), then

\[
H_{\rm rot}
=
R_\phi H R_\phi^{-1}
-\dot\phi\,Q.
\]

The quantity \(\dot\phi=\omega\) is therefore literally an energy splitting conjugate to the flip chirality. If \(\phi=kz-\omega t\), its derivatives similarly act as an abelian lattice connection proportional to \(Q\). A smooth single-valued phase is locally a change of frame; nontrivial physics must come from the time-dependent connection, phase defects/holonomy, coupling to the fixed bulk, nonlinear covariance, or a continuum limit.

#### Flip rate as an exact chiral mass

The four-cell path makes the role of frequency fully explicit. Let \(A\) be the restriction of \(B\) to the active \(P_4\), with the irrelevant scalar \(3I\) removed from the Hamiltonian. Since

\[
\{A,Q\}=0,
\qquad
Q^2=I_4,
\]

the constant-rate rotating-frame operator

\[
D_\omega=A+\omega Q
\]

obeys the exact Dirac identity

\[
D_\omega^2=A^2+\omega^2I_4.
\]

Its characteristic polynomial is

\[
\det(xI-D_\omega)
=x^4-(2\omega^2+3)x^2
+\omega^4+3\omega^2+1,
\]

and its four eigenvalues are

\[
\pm\sqrt{\varphi^2+\omega^2},
\qquad
\pm\sqrt{\varphi^{-2}+\omega^2}.
\]

Hence the absolute spectral gap is

\[
\Delta(\omega)=\sqrt{\varphi^{-2}+\omega^2}.
\]

This gives the proposed “higher frequency means higher \(D\)” idea a precise correction. Higher flip rate really does produce a higher spectral/energy scale in this sector, but the vector-space dimension stays four. Higher **phase count** can enlarge an effective covariance dimension; higher **phase velocity** opens a gap.

There is also an exact synchronization law. Give the two exchanged planes rates \(\omega_1\) and \(\omega_2\), with mass operator \(M=\omega_1Q_1+\omega_2Q_2\). Direct calculation gives

\[
\|\{A,M\}\|_F^2=4(\omega_1-\omega_2)^2.
\]

Thus the golden \(P_4\) sector retains exact chiral symmetry precisely when the two flip rates are locked. Unequal rates provide more dynamical freedom but open a symmetry-breaking channel on the two outer path edges. This is a concrete candidate for a coherent-to-dephased transition, although it is not yet a fluid instability.

The local mass law is not the whole \(15\)-cell story. Reconnect the active path to the eleven fixed cells and use the spectrally equivalent co-rotating representative

\[
H_\omega=3I-B-\omega Q.
\]

The exact full determinant collapses to

\[
\boxed{
\det H_\omega
=36\omega^2(29\omega^2-165)
}.
\]

Besides the photon zero mode at \(\omega=0\), the full system therefore has a second exact zero at

\[
\boxed{
\omega_*^2=\frac{165}{29},
\qquad
|\omega_*|\approx2.3852998.
}
\]

The kernel at either nonzero sign is one-dimensional and mixes \(W\)-even and \(W\)-odd components. In the positive Brandt metric their exact norm fractions are

\[
\frac{74389}{112669}
\quad\text{and}\quad
\frac{38280}{112669},
\]

and the exact vector is stored in receipt 173. The Hellmann–Feynman slope at the positive root is

\[
\left.\frac{d\lambda}{d\omega}\right|_{\omega_*}
=-\frac{33640}{112669}\sqrt{\frac{165}{29}}\ne0,
\]

so this is a transverse eigenvalue crossing, not a tangency. Thus increasing the flip rate opens the isolated \(P_4\) mass gap but, through the rank-two bright coupling to the bulk, closes a full-system mode again at a finite critical rate. **Higher rate is not globally the same as a monotonically higher gap.**

Under the natural normalization \(Q^2=P\), the fraction is internally notable:

\[
165=n_cS\beta_0=3\cdot5\cdot11,
\qquad
29=m_8
\]

in the thesis dictionary; see the [Connes–Yukawa receipt](07_mass_spectrum/sage/75_connes_yukawa_trace.sage) and the [\(E_8\) exponent receipt](05_brandt_hamiltonian/sage/04b_curve_route_E197.sage). Thus \(\omega_*^2=165/29\) is the existing Connes–Yukawa trace divided by the largest \(E_8\) Coxeter exponent. That equality is generated here by the independently reconstructed Brandt matrix and normalized chirality, rather than inserted into the calculation. Its **physical** interpretation is nevertheless open: \(\omega\) is still dimensionless, the map to a measured frequency is unspecified, and repeated framework integers are not by themselves a derivation.

This critical re-opening is the strongest precise version so far of a rate-driven change in “effective \(D\)”: if \(D\) is defined spectrally as the number of available low-energy channels, the channel count changes at \(\omega_*\). It does not prove that the spacetime dimension becomes \(8\), \(16\), or \(24\).

#### Exact phase-rank result

Start from the normalized \(W\)-even carrier supported equally on the four active cells. Under a common winding phase, its four amplitudes have exponents

\[
(+2,-2,+2,-2).
\]

The phase mean vanishes. The averaged quadratic covariance is \(W\)-even, has trace \(1\), and has spectrum

\[
\left\{\frac12,\frac12,0,\ldots,0\right\}.
\]

Its rank is \(2\).

Now give the two exchanged pairs independent phases \((\phi_1,\phi_2)\). Averaging over the phase torus produces

\[
C_{\mathbb T^2}=\frac14P_{\{4,6,7,8\}},
\]

with trace \(1\) and spectrum

\[
\left\{\frac14,\frac14,\frac14,\frac14,0,\ldots,0\right\}.
\]

Its rank is \(4\).

This proves a precise finite statement:

\[
\boxed{
\text{one common phase: rank }2
\quad\longrightarrow\quad
\text{two independent phases: rank }4,
\quad
\text{same total quadratic weight}
}
\]

The added phase does not increase energy in this normalization; it increases the rank and isotropy of the surviving **internal** quadratic covariance. Merely increasing \(\omega\) on one phase circle changes the traversal rate, not this internal rank. Receipt 174 below shows that internal covariance rank and transported output rank are not the same quantity.

The rank-four average and the chiral-mass result concern different limits. A genuinely two-frequency trajectory explores a two-torus when the rates are independent (for example, incommensurate), but unequal rates also break the exact \(P_4\) chiral lock by the formula above. Equal rates preserve the lock, while independent initial phases can still define a rank-four **ensemble** average; one equal-rate time trajectory does not by itself explore the full two-torus. This keeps covariance dimension, frequency, and ensemble dimension logically separate.

### 5.6 Exact stress transfer through the two bright channels

The follow-up [stress-transfer receipt 174](11_qm_brandt_arithmetic/sage/174_spiraling_involution_stress_transfer.sage), with [machine-readable JSON](11_qm_brandt_arithmetic/sage/_out/174_spiraling_involution_stress_transfer.json), evaluates the proposed next test. Define the exit map

\[
L=(I-P)BP.
\]

It has rank \(2\) and only three nonzero output rows, at cells \(3,5,13\). An exact channel basis is

\[
u=e_3+e_5,
\qquad
v=e_{13}.
\]

Both channels are \(W\)-even, have disjoint support, and satisfy

\[
\langle u,u\rangle_G=2,
\qquad
\langle v,v\rangle_G=1,
\qquad
\langle u,v\rangle_G=0.
\]

An eight-Hecke diagonal fingerprint uniquely matches these Brandt cells to the \(j\)-indexed supersingular module:

| Brandt cell | \(j\bmod167\) | CM discriminant | channel |
|---:|---:|---:|:---|
| 3 | 131 | \(-11\) | \(u\) |
| 5 | 30 | \(-19\) | \(u\) |
| 13 | 27 | \(-27\) | \(v\) |

Thus both outputs terminate on class-number-one CM cells. In the earlier [Ricci-shed census](11_qm_brandt_arithmetic/sage/_out/94_ricci_shed_all_primes.txt), all three discriminants remain in the \(p=167\) core; the shed CM cells are instead \(-3,-4,-7\). The two channels therefore have an exact arithmetic distinction—\((-11,-19)\) versus \((-27)\)—but this is not yet a radial/axial spatial distinction.

The odd golden differences remain dark, while their even partners map exactly onto the two channels:

\[
L(d_1)=L(d_2)=0,
\qquad
L(e_4+e_6)=2u,
\qquad
L(e_7+e_8)=2v.
\]

For the equal-amplitude carrier used above, a locked common phase gives

\[
\Sigma_{\rm locked}
=LC_{\rm locked}L^\sharp
=\frac12(u+v)(u+v)^\sharp.
\]

This output has rank \(1\), trace \(3/2\), and sole nonzero eigenvalue \(3/2\). The two graph exits are perfectly coherent and collapse to one transported covariance direction.

Two independently averaged phases instead give

\[
\Sigma_{\rm independent}
=\frac12uu^\sharp+\frac12vv^\sharp,
\]

with rank \(2\), the same trace \(3/2\), and nonzero eigenvalues \(1\) and \(1/2\). Thus independent phase averaging decorrelates the two exact output channels without changing their total transported quadratic weight.

There is an important correction to a naive “one phase equals one output direction” rule. Keep one common phase circle but put the second exchanged pair in exact sine/cosine quadrature with the first. The active covariance still has rank \(2\), yet its transported covariance is exactly

\[
\boxed{
\Sigma_{\rm quadrature}=\Sigma_{\rm independent}
}
\]

and therefore has output rank \(2\). A second phase dimension is sufficient but **not necessary** to activate both stress channels. One \(S^1\) already carries two real quadratures.

More generally, in the channel coordinates \((u,v)\), the attainable real covariance has the form

\[
K=\begin{pmatrix}r&t\\t&s\end{pmatrix},
\qquad
\det K=rs-t^2.
\]

For an actual covariance,

\[
r\ge0,
\qquad
s\ge0,
\qquad
t^2\le rs.
\]

Independent phases and exact quadrature give the diagonal slice \(t=0\); perfect phase locking lies on the rank-one boundary \(t^2=rs\). Because \(u\) is duplicated across two cells, the diagonal output eigenweights are \(2r\) and \(s\); equal transported weights require \(s=2r\), not \(s=r\).

This test therefore **passes the finite rank requirement**: the Brandt dynamics supply two exact, independently weightable, \(W\)-even output channels. The thesis already has a physical two-channel dictionary—shear/EM versus compression/gravity—so the remaining task is not to invent channel labels. It is to align the exact basis \((u,v)\) with that existing dictionary and then map the result to OpenAI’s radial/axial momentum-flux primitives.

### 5.7 Existing thesis channels, ergosphere metric, and chemical potentials

The canonical thesis defines the two directions away from the cuboctahedral Higgs saddle as follows ([Chapter 4 §4.3.3](04_substrate/chapter.md), [Chapter 5 §5.5.8](05_brandt_hamiltonian/chapter.md)):

\[
\begin{array}{ccl}
t\to\varphi &:& \text{icosahedral/golden transverse shear}=\text{EM},\\
t\to0 &:& \text{octahedral longitudinal compression}=\text{gravity}.
\end{array}
\]

Equivalently, in the complex closure defect \(\delta=|\delta|e^{i\chi}\), the angle \(\chi\) selects the shear or compression minimum of the anisotropic Landau hat. Receipt 174 supplies an exact two-dimensional Brandt output space that can carry this already-defined pair.

There is a natural orientation candidate:

\[
\boxed{
u=e_3+e_5\ \longleftrightarrow\ \text{candidate shear/EM output},
\qquad
v=e_{13}\ \longleftrightarrow\ \text{candidate compression/gravity output}.
}
\]

The \(2+1\) support count is suggestive of the usual two-transverse/one-longitudinal split and is compatible with the thesis’s elastic terminology. But two occupied graph cells are not, by themselves, two spatial polarization dimensions. This remains an orientation candidate until the complex closure variables or explicitly defined elastic tensors are mapped into the Brandt basis.

#### The ergosphere changes which metric matters

The positive Brandt stationary metric \(G\) is the metric used for probabilities and the positive covariance cone above. The thesis’s Kerr-ergosphere interpretation instead uses the indefinite energy form

\[
[x,y]_K=x^{\mathsf T}GBy,
\]

whose full signature is \((8^+,7^-)\) ([Chapter 12 §12.1.5](12_cosmology_gravity/chapter.md#sec:what-gravity-is)). Receipt 174 now checks that the two bare output channels form a totally null plane:

\[
\begin{pmatrix}
[u,u]_K &[u,v]_K\\
[v,u]_K &[v,v]_K
\end{pmatrix}
=
\begin{pmatrix}0&0\\0&0\end{pmatrix}.
\]

They become nondegenerate only when completed by the two bright even input states \(s_1=e_4+e_6\) and \(s_2=e_7+e_8\). In the basis \((u,v,s_1,s_2)\), the exact Gram matrix is

\[
\begin{pmatrix}
0&0&4&0\\
0&0&0&2\\
4&0&0&2\\
0&2&2&2
\end{pmatrix},
\]

with determinant \(64\), and it is exactly congruent to

\[
\operatorname{diag}(8,4,-8,-4).
\]

Thus the completed channel sector has signature \((2^+,2^-)\). This is the correct way to incorporate the thesis’s ergosphere: the transported outputs are null directions at the interface, while the input–output completion straddles the positive and negative energy sectors. A positive amplitude covariance can therefore coexist with an indefinite channel energy form; the two statements use different metrics.

#### Flip rate versus chemical potential

The rotating-frame Hamiltonian has the form

\[
H_{\rm rot}\sim H_0-\dot\phi\,Q.
\]

This is algebraically the same \(H-\mu Q\) structure used in the thesis’s grand-canonical primon-gas dictionary ([receipt 142](11_qm_brandt_arithmetic/sage/142_independent_satake_dictionary_and_ihara_poles.sage)). It therefore makes sense to regard

\[
\mu_{\rm drive}=\dot\phi
\]

as a **driven chiral chemical-potential bias**. Under Euclidean continuation, the winding holonomy supplies the imaginary chemical-potential phase, matching the role of the Satake angles. At \(p=2\), the existing dictionary gives

\[
\mu_{\rm golden}=\tfrac12\log2\pm i\theta_2,
\qquad
\mu_{\rm photon}\in\{\log2,0\}.
\]

The new identity \(Q\mathbf1=d_1+d_2\) says that this drive transfers the real-chemical-potential Eisenstein photon into the golden cuspidal sector carrying the complex Satake potentials.

There is one essential qualification. A thermodynamic chemical potential normally couples to a conserved charge, whereas here

\[
\operatorname{rank}[B,Q]=4.
\]

So \(Q\) is not yet the commuting Hartnoll–Yang number-difference charge. It is an exact **non-equilibrium mixing generator**. That is not fatal for the present comparison—the OpenAI Navier–Stokes solution is forced and its oscillatory pulses are driven—but it means \(\dot\phi\) should not be equated to an equilibrium Satake chemical potential without an additional Floquet or open-system construction.

The corrected bridge is therefore

\[
\boxed{
\text{Kerr ergosphere/Krein interface}
+\text{ existing shear–compression channels}
+\text{ driven chemical-potential phase}
\longrightarrow
\text{two transported quadratic flux channels}.
}
\]

What remains is a basis-alignment calculation, not channel discovery: construct the map from the complex closure variables \((|\delta|,\chi)\) or explicitly defined elastic shear/compression tensors into \(\operatorname{span}\{u,v\}\), and then compare that mapped pair with OpenAI’s radial and axial stress primitives.

### 5.8 The explicit jitterbug coordinate is one-dimensional

A further grep through the canonical substrate chapter changes the proposed alignment in a useful way. The displayed Fuller family is

\[
v(t)=\{(\pm1,\pm t,0)\text{ and cyclic permutations}\}.
\]

Receipt [175](04_substrate/sage/175_jitterbug_channel_tangent_audit.sage) checks its local geometry exactly. Because every vertex is affine in the one scalar \(t\), the endpoint displacements from the cuboctahedral saddle satisfy

\[
\Delta_{\rm shear}=-(\varphi-1)\Delta_{\rm compression}.
\]

Thus the named shear and compression endpoints are opposite nonlinear branches of one tangent line; they are not two independent jitterbug tangent vectors. Moreover, the full twelve-vertex second moment is

\[
M_2(t)=\sum_a v_a(t)v_a(t)^{\mathsf T}
=4(1+t^2)I_3,
\qquad
\frac{M_2(t)}{\operatorname{tr}M_2(t)}=\frac13I_3.
\]

The ordinary traceless quadrupole therefore vanishes for every \(t\). In this explicit coordinate model, “shear” is not a conventional second-rank infinitesimal strain. The first shape-sensitive cubic invariant appears at fourth order:

\[
A_4(t)
=\sum_a v_{a,x}^4-3\sum_a v_{a,x}^2v_{a,y}^2
=4(t^4-3t^2+1),
\]

with

\[
A_4(0)=4,
\qquad
A_4(1)=-4,
\qquad
A_4(\varphi)=0,
\qquad
A_4'(1)=-8.
\]

This does not remove the thesis’s two physical channel assignments; it locates their mathematical status. The scalar \(t\) distinguishes two half-branches and their endpoints, while the complex closure extension

\[
\delta=|\delta|e^{i\chi}
\]

is what can supply a genuinely independent phase direction. Consequently, \((u,v)\) should **not** be advertised as the images of two tangents of \(v(t)\). The next defensible construction is an explicit lift

\[
(|\delta|,\chi)
\longrightarrow
\operatorname{span}\{u,v\},
\]

with an anisotropy term that places its shear/EM and compression/gravity minima at the two thesis branches. The spiraling angle and its driven chemical bias naturally act on \(\chi\); the radial defect coordinate \(|\delta|\) remains a separate amplitude/Higgs variable.

### 5.9 Complex time is the natural lift—but the propagator is coupled

The thesis already supplies the needed two-real-coordinate object in Chapter 7 §7.7.1h:

\[
z=a+ib,
\]

where \(a=\operatorname{Re}z\) is flow/decay and \(b=\operatorname{Im}z\) is oscillation/cycle. This is a more precise home for the spiraling construction than adding a new synthetic coordinate by hand. A natural candidate lift of the closure defect is

\[
\boxed{
\delta(z)=\rho(a)e^{i\chi(b)},
\qquad
\chi(b)=\chi_0+\omega b.
}
\]

Here \(\rho\) is the defect or Higgs amplitude, while the imaginary-time coordinate advances the channel-selecting phase. The existing quark construction already uses \(e^{-z\Delta L}\), with real time producing decay and imaginary time producing a phase. The grand-canonical dictionary says the same thing in different variables: an imaginary chemical potential contributes a holonomy \(e^{i\theta Q}\).

For the spiraling Brandt generator, the corresponding finite propagator is

\[
U(z,\omega)=\exp[-z((3I-B)-\omega Q)].
\]

The Laplacian \(L=3I-B\), rather than \(B\), follows the thesis’s complex-time heat-kernel convention and places the Brandt photon at zero energy: \(L\mathbf1=0\). It is essential not to replace the coupled propagator by \(e^{-zL}e^{z\omega Q}\). Receipt 174 gives

\[
\operatorname{rank}[B,Q]=4,
\]

so decay/flow and chiral phase are dynamically coupled. Since \([L,Q]=-[B,Q]\), their first Baker–Campbell–Hausdorff correction is controlled by \(z^2\omega[B,Q]\). This noncommutation is precisely what a driven construction needs to transfer amplitude between the photon and golden sectors, but it prevents a literal equilibrium factorization.

The involution nevertheless gives an exact symmetry:

\[
WLW=L,
\qquad
WQW=-Q
\quad\Longrightarrow\quad
WU(z,\omega)W=U(z,-\omega).
\]

Therefore every conjugation-invariant quantity, including

\[
Z(z,\omega)=\operatorname{Tr}U(z,\omega),
\]

is even in the flip rate. The linear response at \(\omega=0\) vanishes and the first surviving response is quadratic. This is a direct finite-dimensional analogue of the OpenAI mechanism’s zero-mean fast carrier with nonzero quadratic stress.

This also separates three ideas that the combined model needs:

\[
\begin{array}{ccl}
\operatorname{Re}z=a &:& \text{damping, flow, or defect amplitude},\\
\operatorname{Im}z=b &:& \text{oscillation and closure phase},\\
K=GB &:& \text{ergosphere energy sign}.
\end{array}
\]

Complex time supplies phase and decay; the Krein form supplies positive/negative/null energy directions. Neither replaces the other.

### 5.10 Exact complex-time response into the two channels

Receipt [176](11_qm_brandt_arithmetic/sage/176_complex_time_spiral_channel_response.sage) combines the complex-time propagator with the two exact exit channels. Give the two swapped pairs separate drive rates,

\[
H(\omega_1,\omega_2)=(3I-B)-\omega_1Q_1-\omega_2Q_2,
\qquad
U(z)=e^{-zH}.
\]

Starting from the Brandt photon \(\mathbf1\), the drive-dependent output has no quadratic-rate contribution at orders \(z\) or \(z^2\). The first such exit occurs at order \(z^3\):

\[
\boxed{
P_{\rm out}U(z)\mathbf1\big|_{\rm first\ driven\ exit}
=\frac{z^3}{3}
\left(\omega_1^2u+\omega_2^2v\right).
}
\]

Equivalently, the exact coefficients in \(P_{\rm out}H^3\mathbf1\) are

\[
[\omega_1^2]=-2u,
\qquad
[\omega_2^2]=-2v,
\qquad
[\omega_1\omega_2]=0.
\]

The path is structurally transparent:

\[
\text{photon/even}
\xrightarrow{Q}
\text{golden/odd}
\xrightarrow{Q}
\text{bright/even}
\xrightarrow{-B}
\text{output/even}.
\]

This is the first exact dynamical channel map in the comparison. A common rate \(\omega_1=\omega_2\) locks the two output amplitudes, while separate pair rates tune them independently. The response is quadratic in flip rate before any averaging, matching the parity requirement for a zero-mean carrier to leave an even quadratic effect.

What it does **not** yet determine is which rate profile is selected by the complex closure dynamics, or which output becomes continuum shear versus compression. A defensible next ansatz is

\[
\omega_1=\omega_1(\chi),
\qquad
\omega_2=\omega_2(\chi),
\]

with the thesis’s anisotropic closure potential selecting the two minima. That would turn the existing qualitative channel labels into a calculable rate-to-stress map.

### 5.11 Closure-phase anisotropy: channel selection versus Goldstone masslessness

Receipt [177](11_qm_brandt_arithmetic/sage/177_closure_phase_channel_lift.sage) tests the next bridge without discarding any of the preceding structure. Write the complex closure defect as

\[
\delta=\rho e^{i\chi},
\qquad
\rho=|\delta|,
\]

and begin with the thesis’s \(U(1)\)-symmetric Mexican hat,

\[
F_{U(1)}(\rho)
=-\frac a2\rho^2+\frac b4\rho^4,
\qquad a,b>0.
\]

At the broken minimum \(v^2=a/b\), the radial curvature is

\[
m_\rho^2
=\left.\frac{\partial^2F_{U(1)}}{\partial\rho^2}\right|_{\rho=v}
=2a,
\]

while

\[
\frac{\partial^2F_{U(1)}}{\partial\chi^2}=0.
\]

This gives an exact massless Goldstone phase, but the whole circle is degenerate. It does **not** select two special angular minima. Consequently, the two statements currently made together in the thesis—“the photon is the massless Goldstone of the flat \(\chi\) direction” and “the two physical channels are selected by a \(\chi\)-anisotropy”—need an extra qualification.

#### Generic two-minimum anisotropy

The lowest simple term selecting two antipodal phases is

\[
F_{2}(\rho,\chi)
=F_{U(1)}(\rho)
+\kappa\rho^2\sin^2(\chi-\chi_0),
\qquad \kappa>0.
\]

It has the desired minima

\[
\chi=\chi_0,
\qquad
\chi=\chi_0+\pi,
\]

which can be assigned, up to a swap, to shear/EM and compression/gravity. The anisotropy vanishes at both minima, so their radial minimum remains \(v^2=a/b\). However, with the canonical polar kinetic term

\[
\frac12(\partial\rho)^2
+\frac12\rho^2(\partial\chi)^2,
\]

the angular mass is

\[
m_\chi^2
=\left.
\frac1{\rho^2}
\frac{\partial^2F_2}{\partial\chi^2}
\right|_{\chi=\chi_0}
=2\kappa.
\]

Thus a generic channel-selecting anisotropy turns the photon into a pseudo-Goldstone. Exact masslessness then requires \(\kappa=0\), which removes the channel selection. This is not a numerical problem; it is a structural choice.

#### Quartically flat two-minimum alternative

There is a minimal mathematical way to retain two selected phases while keeping the quadratic angular mass zero:

\[
F_{4}(\rho,\chi)
=F_{U(1)}(\rho)
+\kappa\rho^4\sin^4(\chi-\chi_0).
\]

Unlike \(\rho^2\sin^4\chi\), this term is analytic at \(\delta=0\): after rotating the field by \(\chi_0\), it is simply the fourth power of one Cartesian component of the complex order parameter.

The same two phases are minima, but

\[
\left.
\frac{\partial^2F_4}{\partial\chi^2}
\right|_{\chi=\chi_0}=0,
\qquad
\left.
\frac{\partial^4F_4}{\partial\chi^4}
\right|_{\chi=\chi_0}
=24\kappa\rho^4.
\]

The angular mode is therefore massless at quadratic order and first feels the channel anisotropy quartically. This is compatible with a zero quadratic photon mass, but it is no longer a Goldstone theorem: the continuous \(U(1)\) has been reduced to a discrete two-minimum structure, and the vanishing quadratic term is an additional flatness condition. The Brandt involution by itself does not yet forbid the generic \(\sin^2\chi\) term, so a symmetry, Ward identity, or dynamical cancellation would have to protect this quartic flatness.

The honest alternatives are therefore:

1. retain exact \(U(1)\) and an exact Goldstone, while treating shear/compression as non-selected directions or as data external to the hat;
2. use a generic two-minimum anisotropy and call the phase a pseudo-Goldstone with \(m_\chi^2=2\kappa\);
3. derive a protection mechanism eliminating the quadratic anisotropy while retaining a quartically flat two-channel potential.

#### A phase partition of the two exact Brandt rates

Independently of which potential is chosen, a minimal nonnegative rate partition can be written using

\[
c=\cos(\chi-\chi_0),
\qquad -1\le c\le1,
\]

as

\[
\boxed{
\omega_1^2=\frac{\Omega^2}{2}(1+c),
\qquad
\omega_2^2=\frac{\Omega^2}{2}(1-c).
}
\]

It preserves the total squared flip rate,

\[
\omega_1^2+\omega_2^2=\Omega^2,
\]

and inserts into receipt 176 to give

\[
\boxed{
P_{\rm out}U(z)\mathbf1\big|_{\rm first\ driven\ exit}
=\frac{z^3\Omega^2}{6}
\left[(1+c)u+(1-c)v\right].
}
\]

At the two selected phases,

\[
\begin{array}{ccl}
\chi=\chi_0 &\Longrightarrow& z^3\Omega^2u/3,\\
\chi=\chi_0+\pi &\Longrightarrow& z^3\Omega^2v/3,
\end{array}
\]

while \(c=0\) gives equal **raw amplitudes** in \(u\) and \(v\). Because \(\|u\|_G^2=2\) and \(\|v\|_G^2=1\), equal raw amplitudes are not equal positive-metric channel weights; the normalization condition remains the \(s=2r\) relation found in receipt 174.

This phase partition is exact as a parametrization and is compatible with the two channel endpoints. It is not yet selected by \(B_2(167)\). The offset \(\chi_0\), the assignment of \(u\) versus \(v\) to shear versus compression, and the function relating the complex-time coordinate \(b=\operatorname{Im}z\) to \(\chi\) remain physical inputs. If \(\chi(b)=\chi_0+\Omega b\), then \(H\) becomes explicitly \(b\)-dependent through \(\omega_i(\chi(b))\); finite evolution must then use a time-ordered exponential rather than the constant-rate propagator of receipt 176. Receipt 176 is the exact local/frozen-phase response on which that driven calculation can be built.

### 5.12 The graph-generated angular determinant is asymmetric

Receipt [178](11_qm_brandt_arithmetic/sage/178_two_rate_phase_resonance.sage) computes the exact two-rate determinant of the Laplacian drive:

\[
\boxed{
\det(L-\omega_1Q_1-\omega_2Q_2)
=36\left(
29\omega_1^2\omega_2^2
-132\omega_1^2
+66\omega_1\omega_2
-99\omega_2^2
\right).
}
\]

This contains more information than the leading output amplitude. Receipt 176 found no mixed \(\omega_1\omega_2\) contribution in the first transported channel vector, but the determinant contains the exact mixed term \(66\omega_1\omega_2\). Thus the leading outgoing quadratic flux is insensitive to the relative signs of the two drives, while the internal spectrum retains that phase information.

The equal-sign diagonal gives the resonance already found in receipt 173:

\[
\omega_1=\omega_2=\omega
\quad\Longrightarrow\quad
\det H
=36\omega^2(29\omega^2-165),
\]

so the nonzero zero-mode crossing is

\[
\omega^2=\frac{165}{29}.
\]

The opposite-sign diagonal gives a second, distinct crossing:

\[
\omega_1=-\omega_2=\omega
\quad\Longrightarrow\quad
\det H
=36\omega^2(29\omega^2-297),
\]

and therefore

\[
\boxed{
\omega^2=\frac{297}{29}.
}
\]

The two rate configurations have the same squared rates and hence the same leading output vector in receipt 176, but different internal resonances. This separates a stress-like observable from a phase-sensitive spectral observable exactly.

Driving only one pair gives

\[
\det(L-\omega_1Q_1)=-4752\omega_1^2,
\qquad
\det(L-\omega_2Q_2)=-3564\omega_2^2.
\]

Apart from the photon zero at zero drive, neither pure-channel axis has a finite nonzero determinant root. The nonzero resonance is therefore a genuinely mixed-channel phenomenon.

Using the fixed-total-rate parametrization

\[
\omega_1=\Omega\cos\frac\chi2,
\qquad
\omega_2=\Omega\sin\frac\chi2,
\]

the determinant becomes

\[
\boxed{
\det H
=261\Omega^4\sin^2\chi
-594\Omega^2(7+\cos\chi-2\sin\chi).
}
\]

For \(\sin\chi\ne0\), its nonzero root is

\[
\boxed{
\Omega_{\rm res}^2(\chi)
=\frac{66(7+\cos\chi-2\sin\chi)}
{29\sin^2\chi}.
}
\]

The numerator is strictly positive on the whole phase circle because

\[
7+\cos\chi-2\sin\chi
\ge 7-\sqrt5>0.
\]

The resonance diverges as \(\sin\chi\to0\), precisely the two pure-channel endpoints. At \(\chi=\pi/2\), the rates have equal signs and \(\Omega^2=2\omega^2=330/29\). At \(\chi=-\pi/2\), they have opposite signs and \(\Omega^2=2\omega^2=594/29\).

This determinant does generate a nontrivial angular dependence, but it is **not** the symmetric, degenerate two-minimum potential postulated in the qualitative Landau paragraph. Its quadratic directional factor has antipodal extrema proportional to \(7\pm\sqrt5\), not equal minima. That asymmetry is consistent with the unequal graph channels—\(u\) has two-cell support and \(v\) has one-cell support—but it means the desired shear/compression potential cannot simply be read off from \(\det H\).

Turning this determinant into an effective potential would require specifying the functional measure, whether the relevant object is \(\log\det H\), \(\log|\det H|\), a zeta-regularized determinant, or a complex-time contour, and how the persistent photon zero is removed or regulated. Receipt 178 is the exact finite spectral input to that calculation; it is not yet the effective action itself.

### 5.13 Ricci squeezing and the Ward identity: the actual Goldstone-protection mechanism

The preceding static-potential audit was deliberately literal: if the photon is protected only because the closure potential is flat in \(\chi\), then adding a generic two-channel anisotropy gives it a mass. The framework contains a stronger proposed mechanism, however, and it changes the question. Gravity is not merely another angular minimum on the same Mexican hat. In Chapter 4 it is the Ollivier–Ricci compression of the Brandt geometry, with the flow parameter read as the radial attractor depth \(\rho=1/r\), while the photon/time direction is protected by the row-sum Ward identity.

The canonical Ward statement at the undeformed vacuum point is

\[
B\mathbf 1=3\mathbf 1,
\qquad
H_0\mathbf 1=(3I-B)\mathbf1=0.
\]

This is the exact algebraic reason that the Eisenstein/photon vector is massless. The Mexican-hat statement \(\partial_\chi^2F=0\) and the graph statement \(H_0\mathbf1=0\) are compatible, but the latter is the sharper protection condition for a geometry that is itself moving.

Receipt [179](11_qm_brandt_arithmetic/sage/179_ricci_ward_goldstone_protection.sage) now tests what happens to this identity under the actual Ricci tangent. Let \(W(\rho)\) denote the flowing weighted adjacency operator and let

\[
d_i(\rho)=\sum_j W_{ij}(\rho),
\qquad
D(\rho)=\operatorname{diag}(d_1(\rho),\ldots,d_{15}(\rho)).
\]

There are then two different operators which agree only at the initial 3-regular point:

\[
H_{\rm fixed}(\rho)=3I-W(\rho),
\qquad
L_{\rm geom}(\rho)=D(\rho)-W(\rho).
\]

Their Ward behavior is completely different:

\[
H_{\rm fixed}(\rho)\mathbf1
=3\mathbf1-d(\rho),
\]

so the old photon vector remains massless only if every flowing row sum remains exactly 3, whereas

\[
\boxed{
L_{\rm geom}(\rho)\mathbf1=0
}
\]

is an identity for every weighted graph at every point of the flow. This does not require the weights to remain regular. It is the discrete version of the continuum identity \(\Delta_g1=0\) for every metric \(g\).

#### The existing total-weight Ricci flow does not preserve the fixed-degree Ward identity

The normalized Ollivier–Ricci flow used in Chapter 4 preserves total edge weight. Its exact initial tangent at \(B_2(167)\) is

\[
\dot W_{ij}=B_{ij}(\bar\kappa_w-\kappa_{ij}),
\qquad
\bar\kappa_w=-\frac3{20}.
\]

Receipt 179 reproduces the exact curvatures and finds

\[
\dot W\mathbf1=
\frac1{60}
\begin{pmatrix}
-67&33&53&13&-7&13&-7&-47&-47&53&73&-27&-27&-47&13
\end{pmatrix}^{\!T}
\ne0.
\]

Therefore

\[
H_{\rm fixed}(\rho)\mathbf1
=-\rho\dot W\mathbf1+O(\rho^2)
\ne0
\]

immediately. This is an exact first-order obstruction, not a long-time numerical artifact. The older saved trajectory in receipt 51 exhibits the same effect nonlinearly: the row-sum spread moves from 0 at \(t=0\) to \(0.229885\) after the first step and \(5.42518\) at \(t=6\); the constant vector’s overlap with the nearest eigenvector falls from 1 to \(0.267326\), while its normalized residual grows to \(0.486175\). That older run recomputed curvature only periodically and should not be treated as the exact fixed-point trajectory, but its first-order diagnosis is confirmed exactly by receipt 179.

The thesis already contains a separately **Ward-normalized** tangent,

\[
V_{ij}=B_{ij}\left(\kappa_i^{\rm local}-\kappa_{ij}\right),
\qquad
\kappa_i^{\rm local}=\sum_kP_{ik}\kappa_{ik},
\]

for which

\[
V\mathbf1=0.
\]

It preserves the fixed-degree photon:

\[
[3I-(B+\rho V)]\mathbf1=0.
\]

But this is not the Chapter 4 total-weight flow. Receipts 61 and 165 already proved the exact difference

\[
\boxed{
V-\dot W
=\operatorname{diag}(\kappa_i^{\rm local}-\bar\kappa_w)B.
}
\]

Thus there are two legitimate resolutions, and they must not be conflated:

1. keep the total-weight Ricci flow, but replace \(3I-W(\rho)\) by the degree-tracking geometric Laplacian \(D(\rho)-W(\rho)\);
2. keep the fixed-degree Hamiltonian \(3I-W(\rho)\), but alter the flow by a row-wise Ward normalization so that \(W(\rho)\mathbf1=3\mathbf1\).

The first is the canonical weighted-graph construction. The second retains the original Brandt normalization. They agree at \(\rho=0\), but their nonlinear dynamics need not agree.

#### What “gravity squeezes the sphere/torus” means mathematically

The clean continuum model is a family of metrics rather than an angular potential. For a round two-sphere,

\[
g(s)=R(s)^2g_{S^2(1)},
\]

unnormalized Ricci flow gives

\[
\boxed{R(s)^2=R_0^2-2s.}
\]

The sphere shrinks, but its rotational isometries survive. In particular,

\[
\Delta_{g(s)}1=0
\]

for every radius. Gravity has changed the kinetic geometry without creating a potential for the symmetry direction. This is precisely the pattern needed for geometric Goldstone protection.

A flat two-torus is different. For

\[
g_{T^2}=a^2d\theta^2+b^2d\chi^2
\]

with constant \(a,b\), all Christoffel symbols and the intrinsic Ricci tensor vanish. Therefore ordinary intrinsic Ricci flow does **not** squeeze this flat torus at all. A toroidal closure can still be squeezed by an ambient gravitational field, by a warped/product flow, by Chern–Ricci collapse of an elliptic fiber, or by the discrete graph surgery already used in the thesis, but one must name that coupling. “Ricci flow squeezes a flat torus” is not correct without this additional structure.

This distinction fits the thesis’s corrected geometry. Its ambient cell uses the Hopf structure

\[
S^1\longrightarrow S^7\longrightarrow\mathbb{CP}^3,
\]

while the physical 8D horizon is \(S^6\), not \(S^7\). The relevant “torus” may instead be the elliptic complex-time curve or the lepton’s toroidal self-closure. Those are not automatically the same geometric object. The report therefore keeps three possibilities separate:

- a shrinking spherical/base geometry;
- a collapsing or ambiently squeezed \(S^1\)/elliptic fiber;
- the closure order parameter’s target-space phase circle.

Only the third is directly the Goldstone circle of the Landau functional.

#### Target-space phase versus a Kaluza–Klein circle

Let the complex closure field be

\[
\delta(x,\rho)=f(\rho)e^{i\chi(x,\rho)}.
\]

The most direct Ward-protected phase action is

\[
S_\chi=
\frac12\int d^dx\,\sqrt{|g(\rho)|}\,
f(\rho)^2g^{\mu\nu}(\rho)
\partial_\mu\chi\,\partial_\nu\chi,
\]

with no \(V(\chi)\). The shift symmetry

\[
\chi\mapsto\chi+c
\]

gives the current

\[
J^\mu=f(\rho)^2\partial^\mu\chi,
\qquad
\nabla_\mu J^\mu=0,
\]

and forbids a \(\chi^2\) term. Ricci/gravitational squeezing may change \(f(\rho)\), the metric, the decay constant, and the local propagation speed, but as long as the shift is exact it cannot generate a phase mass:

\[
\boxed{m_\chi^2=\left.\partial_\chi^2V\right|_{\rm vacuum}=0.}
\]

This must not be confused with a field propagating *on* a compact spatial circle of radius \(r\). Its Kaluza–Klein harmonics have

\[
\lambda_m=\frac{m^2}{r^2}.
\]

The constant \(m=0\) harmonic remains zero when the circle shrinks, but every nonzero harmonic becomes heavier. Thus a squeezed physical torus does not by itself prove that a propagating photon polarization is massless. The Ward identity must identify the photon with the protected zero/gauge direction, not merely with an arbitrary winding mode.

#### Complex time makes the protection pathwise

The thesis’s complex time and its Ricci parameter must also remain distinct. The Ricci/attractor parameter is radial depth \(\rho=1/r\); complex time is \(z=a+ib\). If the evolving generator obeys

\[
H(\rho)\mathbf1=0
\]

at every radial slice, then even a noncommuting, path-ordered evolution fixes the photon vector:

\[
\mathcal P\exp\!\left(-\int H(\rho)\,dz(\rho)\right)\mathbf1
=\mathbf1.
\]

No factorization assumption is needed. This remains true whether \(dz\) points along the real dissipative direction, the imaginary oscillatory direction, or a mixed complex contour. In contrast, the fixed-degree operator built from the present total-weight Ricci flow fails the hypothesis at first order.

The same separation fixes the direction-of-time language. The sheet or
complex-time carrier is reversible:

\[
\Theta e^{-isA}\Theta^{-1}=e^{+isA}.
\]

The involution and its antiunitary extension therefore supply both signs of
\(s\), not a preferred future. The bulk family \(\mathcal W(\tau)\) supplies
an arrow only if its actual equation selects an oriented branch and a monotone
\(\mathcal M[\mathcal W]\). A phase-dressed mirror

\[
J(\tau)=R_{\phi(\tau)}J_0R_{-\phi(\tau)},\qquad J(\tau)^2=I,
\]

remains reversible at every instant even while its bulk envelope is ordered by
\(\tau\). Thus “time goes back and forth; the bulk moves it forward” is a
two-parameter statement, not an identification of complex time with Ricci
time. In the OpenAI comparison the oscillatory pulses are the reversible
carrier and the shrinking similarity envelope is the monotone background;
reading those as microscopic time and bulk time is a framework analogy, not a
claim of the Navier--Stokes proof.

The proposed arrow is more specific than membership in the sheet-odd sector:
it is the signed chiral circulation on the two golden corner modes. Define

\[
V_g=\operatorname{span}\{\psi_+,\psi_-\},\qquad
B|_{V_g}=\operatorname{diag}(\varphi^{-1},-\varphi),
\]

and orient this real plane by

\[
\mathcal J_g\psi_+=\psi_-,\qquad
\mathcal J_g\psi_-=-\psi_+,\qquad
\mathcal J_g^2=-I_{V_g}.
\]

A path

\[
\Psi_g(s)=\rho(s)
\bigl(\cos\phi(s)\,\psi_+ + \sin\phi(s)\,\psi_-\bigr)
\]

has signed spin \(\omega_g=d\phi/ds\), and time reversal changes its sign.
If \(\hat n_g(\tau)\) is gravity's unit principal compression direction and
\(P_g=\hat n_g\hat n_g^{\mathsf T}\), the proposed bulk lock is

\[
(I-P_g)\boldsymbol\Omega_g=0,\qquad
\boldsymbol\Omega_g\cdot\hat n_g>0
\quad\text{for every physical bulk slice }\tau.
\]

The first equation removes spin transverse to the compression line; the
inequality selects its positive orientation. This remains meaningful while
\(\lVert\boldsymbol\Omega_g\rVert\) varies and excludes a zero-spin crossing.
Direct multiplication gives

\[
[B|_{V_g},\mathcal J_g]
=-\sqrt5\begin{pmatrix}0&1\\1&0\end{pmatrix}\ne0.
\]

Thus the circulation is not a static Hecke
symmetry and must be maintained by the driven bulk/Ricci dynamics. The golden
pair, its eigenvalues and this noncommutation are exact finite statements.
The alignment law and the existence of a dynamically preserved positive
branch are a framework identification/open problem, not a theorem of the
OpenAI Navier--Stokes paper.

[Receipt 198](04_substrate/sage/198_golden_chiral_111_bulk_alignment.sage)
now derives the finite common axis. The axis-selected quotient of receipt 188
uses the two modes with coefficient vectors

\[
u=(1,-1,0),\qquad v=(0,1,-1),
\]

and these satisfy

\[
u\cdot[111]=v\cdot[111]=0,\qquad u\times v=[111].
\]

For a three-channel amplitude \(c=(c_R,c_G,c_B)\),

\[
c=\bar c\,\mathbf1_3+c_\perp,
\qquad
\bar c=\frac{c_R+c_G+c_B}{3},
\qquad
\mathbf1_3^{\mathsf T}c_\perp=0.
\]

Thus \(P_{111}c=\bar c\mathbf1_3\) is the color-balanced symmetric
component and \(u,v\) span the color-imbalance plane. The induced three-cycle
has determinant \(+1\) on this plane, while a color reflection has determinant
\(-1\). Its oriented area rate is therefore cycle-invariant but
reflection-odd: a chirality whose axial-vector form lies on the balanced
\(\mathbf1_3\parallel[111]\) line.

Consequently, for \(q=a u+b v\),

\[
q\times\dot q=(a\dot b-b\dot a)[111].
\]

The tetrahedral compression gives the same line independently through
\(dc/ds=-\tfrac23[111]\), and the collective equal-spin Kerr charge is
\(\mathbf J_{\rm K}=j[111]\). A minimal permutation-invariant transverse
energy is

\[
V_\perp=\frac{\kappa}{6}\sum_{i<j}(J_i-J_j)^2
=\frac{\kappa}{2}\mathbf J^{\mathsf T}(I-P_{111})\mathbf J,
\]

with Euler derivative

\[
\frac{\partial V_\perp}{\partial\mathbf J}
=\kappa(I-P_{111})\mathbf J.
\]

Its kernel is exactly the equal-spin \([111]\) line, and every
\(S_3\)-equivariant flow preserves that line. The existing stationary grand
generator contributes \(-\sum_i\Omega_iJ_i=-3\omega j\) on the equal-spin
branch. It is invariant under simultaneous reversal
\((\omega,j)\mapsto(-\omega,-j)\) and favors parallel signs at fixed nonzero
magnitudes. The [full derivation](04_substrate/sage/198_golden_chiral_111_bulk_alignment.md)
records 48 exact checks. What remains open is the microscopic origin of the
spin-sector square and its coefficient, the identification
\(\omega_g=\Omega_{\rm Kerr}\), the Lorentzian photon map, a Kerr solution of
the effective action and the bulk monotone.

#### How this changes the two-channel interpretation

The shear/EM and compression/gravity channels need not be two minima of \(V(\chi)\). They can instead be two tensorial responses of an evolving geometry while the closure phase remains an exact gauge orbit. In that interpretation:

- Ricci flow selects how the metric redistributes shear into compression;
- the Ward identity protects the photon direction throughout that redistribution;
- the two Brandt output channels \(u\) and \(v\) are projections of the geometric response, not explicitly symmetry-breaking angular minima;
- the phase-dependent rate partition of §5.11 is a kinematic coordinate map unless a Ward-covariant coupling is supplied.

This resolves the structural conflict identified in §5.11 without deleting it. A generic static \(\sin^2\chi\) anisotropy still makes a pseudo-Goldstone, exactly as receipt 177 found. The Ricci/Ward route avoids that term: gravity squeezes the metric or radial amplitude while the phase orbit remains an isometry. The outstanding task is not to tune the anisotropy to be quartically flat; it is to construct the joint evolving operator for which the Ward identity is exact.

### 5.14 The Krein-signed consequence: three compatible pairs, but not yet all three structures

The Ward zero mode and the Krein sign do different jobs. The Ward identity controls the kernel. The Krein form controls the positive/negative energy decomposition and the appropriate notion of adjointness. Receipt 179 shows that they coincide cleanly at the undeformed regular point but separate under Ricci squeezing.

Let

\[
M=\operatorname{diag}(1/w_i),
\qquad
MB=B^TM,
\qquad
K_0=MB.
\]

For the actual total-weight Ricci tangent, every two orientations of an edge receive the same curvature factor, so

\[
M W(\rho)=W(\rho)^TM
\]

continues to hold. Defining the co-moving signed form

\[
K(\rho)=MW(\rho),
\]

gives

\[
W(\rho)^T K(\rho)=K(\rho)W(\rho).
\]

Because \(H_{\rm fixed}=3I-W\) is a polynomial in \(W\), it is also exactly self-adjoint in this co-moving Krein form. Thus the total-weight flow plus the fixed-degree Hamiltonian preserves a simple signed structure—but, as shown above, it loses the Ward zero mode.

The degree-tracking Laplacian does the complementary job:

\[
L_{\rm geom}\mathbf1=0,
\qquad
ML_{\rm geom}=L_{\rm geom}^TM.
\]

It is Ward-protected and self-adjoint in the positive reversible metric \(M\). But it is not automatically self-adjoint in the simple signed form \(K(\rho)=MW(\rho)\). Receipt 179 finds the exact symbolic defect

\[
L_{\rm geom}^TK-KL_{\rm geom}
\]

has rank 14 away from the regular point.

Finally, the row-normalized tangent keeps

\[
[3I-(B+\rho V)]\mathbf1=0,
\]

but loses self-adjointness in the fixed reversible metric \(M\); its exact metric defect also has rank 14.

The result is a precise compatibility table:

| deformation/operator choice | Ward zero mode | fixed positive metric \(M\) | simple co-moving Krein form \(K=MW\) |
|---|---:|---:|---:|
| total-weight flow with \(3I-W\) | no | yes | yes |
| total-weight flow with \(D(W)-W\) | yes | yes | no, rank-14 defect |
| Ward-normalized flow with \(3I-W\) | yes | no | not established |

Receipt 179 goes one step further and constructs an exact algebraic completion. Define the \(K\)-orthogonal projector away from the Ward vector by

\[
P_K
=I-\frac{\mathbf1(\mathbf1^TK)}{\mathbf1^TK\mathbf1},
\]

and take the \(K\)-self-adjoint part of the geometric Laplacian,

\[
L_K
=\frac12\left(L_{\rm geom}+K^{-1}L_{\rm geom}^TK\right).
\]

Then

\[
\boxed{
H_{\rm cov}=P_KL_KP_K
}
\]

satisfies all three exact identities

\[
H_{\rm cov}\mathbf1=0,
\qquad
H_{\rm cov}^TK=KH_{\rm cov},
\qquad
H_{\rm cov}(0)=3I-B.
\]

This proves that Ward and Krein compatibility are not algebraically inconsistent with the actual Ricci tangent. It also reveals the remaining obstruction: \(H_{\rm cov}\) is nonlocal on the original Brandt graph. At symbolic first order it has 172 directed off-diagonal entries outside the support of \(B\). The projection therefore supplies an exact existence construction, but not yet a nearest-neighbor Hamiltonian, a graph-local action, or a microscopic dynamical derivation.

This is the next real bridge in its narrowed form. The framework needs a **local Ward- and Krein-compatible covariant flow**, not a cancellation inferred solely from the \((8^+,7^-)\) mode count. For a radial flow parameter, one natural formulation introduces a connection \(A_\rho\) and demands

\[
\nabla_\rho K
=\partial_\rho K-A_\rho^\dagger K-KA_\rho=0,
\qquad
H(\rho)\mathbf1=0.
\]

If the same parameter were instead physical real time and \(i\partial_t\psi=H\psi\), conservation of the time-dependent Krein norm would require

\[
\dot K+i(H^\dagger K-KH)=0.
\]

The thesis explicitly says the Ricci parameter is radial depth, so the first, connection-based equation is the appropriate candidate here. Complex time can then act on the fields over each radial slice without being identified with the Ricci flow itself.

The substantive conclusion is therefore sharper than “Krein signs cancel the Goldstone mass.” They do not need to. The photon is protected by the Ward kernel; the signed metric governs energy and unitarity. Gravity may squeeze the spherical/base and toroidal/fiber geometry while the Ward orbit remains exact. The exact projected operator proves simultaneous Ward/Krein compatibility exists, but its nonlocality means the current discrete implementation has not yet supplied the required **local** operator or connection.

### 5.15 A rigorous theorem for “energy is involution; gravity is compression”

The phrase can be made exact only after separating a definition, a finite theorem, and three physical identifications. Receipt [180](11_qm_brandt_arithmetic/sage/180_involution_energy_ricci_compression.sage) performs that separation and passes 24 exact checks.

#### Definition: the kinetic energy of the moving involution

Let \(W\) be the level-prime Atkin–Lehner involution and let \(Q_1,Q_2\) be the two exact diagonal generators supported on the exchanged pairs \((4,6)\) and \((7,8)\). They obey

\[
W^2=I,
\qquad
WQ_iW=-Q_i,
\qquad
Q_1Q_2=0.
\]

For two phase angles define

\[
R(\phi_1,\phi_2)
=\exp(i\phi_1Q_1+i\phi_2Q_2),
\qquad
J(\phi_1,\phi_2)=RWR^{-1}.
\]

Because \(J\) is conjugate to \(W\),

\[
\boxed{J(\phi_1,\phi_2)^2=I}
\]

for every pair of phases. Receipt 180 verifies this as an exact Laurent-polynomial matrix identity, not by sampling angles numerically.

Let

\[
\omega_i=\dot\phi_i,
\qquad
A=\omega_1Q_1+\omega_2Q_2.
\]

The instantaneous motion of the involution is

\[
\dot J=i[A,J].
\]

Since \(AJ=-JA\), this becomes

\[
\dot J=2iAJ.
\]

The Brandt module has the positive reversible metric

\[
G=\operatorname{diag}(1/w_i),
\qquad
W^TGW=G.
\]

For an operator \(X\), write

\[
X^{\dagger_G}=G^{-1}X^\dagger G.
\]

The natural positive quadratic kinetic functional of the moving involution is then defined by

\[
E_{\rm flip}
:=\frac18\operatorname{Tr}
\left(\dot J^{\dagger_G}\dot J\right).
\]

The factor \(1/8\) is a normalization: there are two two-dimensional exchange planes and \(\operatorname{Tr}(Q_1^2)=\operatorname{Tr}(Q_2^2)=2\).

#### Theorem 1: involution energy is exactly the squared flip rate

Using \(J^{\dagger_G}J=I\), the anticommutation of \(A\) and \(J\), and

\[
A^2=\omega_1^2Q_1^2+\omega_2^2Q_2^2,
\]

one obtains

\[
\begin{aligned}
\operatorname{Tr}(\dot J^{\dagger_G}\dot J)
&=4\operatorname{Tr}(A^2)\\
&=4\left(2\omega_1^2+2\omega_2^2\right)\\
&=8(\omega_1^2+\omega_2^2).
\end{aligned}
\]

Therefore

\[
\boxed{
E_{\rm flip}=\omega_1^2+\omega_2^2.
}
\]

In particular,

\[
E_{\rm flip}(-\omega_1,\omega_2)
=E_{\rm flip}(\omega_1,\omega_2)
=E_{\rm flip}(\omega_1,-\omega_2).
\]

This is the rigorous content of “energy is involution”: once energy is defined as the positive kinetic norm of the moving involution, it is exactly the sum of the squared flip rates. The finite algebra proves the equality. It does **not** prove from first principles that this chosen kinetic functional is the physical stress-energy of nature; that is the action-level postulate.

#### Theorem 2: involution energy exits as an even quadratic channel response

Let

\[
L_0=3I-B,
\qquad
H=L_0-\omega_1Q_1-\omega_2Q_2,
\qquad
U(z)=e^{-zH},
\]

and let \(P_{\rm out}=I-Q_1^2-Q_2^2\). Define the two exact output vectors

\[
u=e_3+e_5,
\qquad
v=e_{13}.
\]

Receipt 180 proves the full vector identities

\[
P_{\rm out}H\mathbf1=0,
\qquad
P_{\rm out}H^2\mathbf1=0,
\]

and

\[
\boxed{
P_{\rm out}H^3\mathbf1
=-2\left(\omega_1^2u+\omega_2^2v\right).
}
\]

Consequently the first nonzero output in the exact Taylor series is

\[
\boxed{
P_{\rm out}U(z)\mathbf1
=\frac{z^3}{3}
\left(\omega_1^2u+\omega_2^2v\right)
+O(z^4).
}
\]

There is no linear rate term and no mixed \(\omega_1\omega_2\) term at this order. Thus the same squared rates appearing in \(E_{\rm flip}\) are precisely the coefficients transported into the two channels.

This establishes an exact finite chain:

\[
\boxed{
\text{moving involution}
\longrightarrow
(\omega_1^2,\omega_2^2)
\longrightarrow
\text{two even output amplitudes}.
}
\]

No continuum stress tensor has been used in this theorem.

#### Theorem 3: the Ricci vector field has the exact compression sign pattern

At the Brandt point, the total-weight-normalized Ollivier–Ricci tangent is

\[
\dot W_{ij}=B_{ij}(\bar\kappa_w-\kappa_{ij}),
\qquad
\bar\kappa_w=-\frac3{20}.
\]

For the most positively curved edges, \(\kappa=+1/3\),

\[
\bar\kappa_w-\kappa
=-\frac3{20}-\frac13
=-\frac{29}{60}<0,
\]

so their weights decrease. For the most negatively curved edges, \(\kappa=-2/3\),

\[
\bar\kappa_w-\kappa
=-\frac3{20}+\frac23
=\frac{31}{60}>0,
\]

so their weights increase. Receipt 180 verifies these signs on every edge in the two curvature classes and also verifies

\[
\sum_{i<j}\dot W_{ij}=0.
\]

This is the rigorous finite content of compression: the normalized flow transfers weight away from the high-curvature/shear edges and toward the strongly negative-curvature/bottleneck edges. Calling those receiving edges “gravity/compression” is the thesis’s physical dictionary; the sign transfer itself is exact.

#### Conditional theorem 4: if compression energy drives Ricci flow, the Ward photon remains massless

Now state the missing coupling rather than hiding it. Assign the \(v\)-channel to compression and postulate

\[
\boxed{
\frac{dW}{d\tau}
=\gamma\,\omega_2^2\,\mathcal R(W),
\qquad
\gamma\ge0,
}
\]

where \(\mathcal R(W)\) is the normalized Ollivier–Ricci vector field. At first order this is

\[
W(\tau)=B+\gamma\tau\omega_2^2\dot W+O(\tau^2).
\]

The conclusions are immediate and exact:

\[
\omega_2\mapsto-\omega_2
\quad\Longrightarrow\quad
\frac{dW}{d\tau}\text{ unchanged},
\]

so reversing the microscopic flip does not reverse gravity, while

\[
\omega_2=0
\quad\Longrightarrow\quad
\frac{dW}{d\tau}=0
\]

in this coupled sector.

Define the evolving Hamiltonian by the degree-tracking Laplacian

\[
D(W)_{ii}=\sum_jW_{ij},
\qquad
H_{\rm grav}(W)=D(W)-W.
\]

Then, independently of the value of \(\omega_2\), the curvature distribution, or the nonlinear Ricci trajectory,

\[
\boxed{
H_{\rm grav}(W)\mathbf1
=D(W)\mathbf1-W\mathbf1
=0.
}
\]

Therefore, **conditional on the displayed coupling and channel assignment**, involution energy can drive compression while the Ward photon remains exactly massless.

#### Exact logical boundary

The full statement now has a transparent proof dependency:

| Link | Status |
|---|---|
| \(J^2=I\) | exact matrix theorem |
| \(E_{\rm flip}=\omega_1^2+\omega_2^2\) | exact after defining the positive kinetic functional |
| first output \(=z^3(\omega_1^2u+\omega_2^2v)/3\) | exact Brandt/complex-time theorem |
| Ricci tangent transfers weight from \(\kappa=+1/3\) to \(\kappa=-2/3\) edges | exact finite computation |
| \(v\) is the continuum longitudinal/compression channel | identification, not yet derived |
| \(\omega_2^2\) multiplies the Ricci vector field | explicit coupling postulate |
| Ricci compression is physical gravity | framework identification |
| \([D(W)-W]\mathbf1=0\) throughout the coupled flow | exact Ward identity |

One further point is important. The bare compression candidate \(v=e_{13}\) is null in the thesis’s Krein form:

\[
v^T(GB)v=0.
\]

Therefore the positive flip energy cannot be the isolated output channel’s Krein norm. It lives upstream in the kinetic motion of the involution, or in the nondegenerate completed input–output sector of §5.7. This is exactly consistent with the phrase “energy is involution”: the energy belongs to the flipping process; gravity is the compressive geometric response that process drives.

The strongest statement currently justified is consequently

\[
\boxed{
\begin{gathered}
J^2=I,
\qquad
E_{\rm flip}=\omega_1^2+\omega_2^2,
\\[2mm]
P_{\rm out}U(z)\mathbf1
=\frac{z^3}{3}(\omega_1^2u+\omega_2^2v)+O(z^4),
\\[2mm]
\frac{dW}{d\tau}=\gamma\omega_2^2\mathcal R(W)
\quad\Longrightarrow\quad
[D(W)-W]\mathbf1=0.
\end{gathered}
}
\]

The first two lines are unconditional finite theorems. The implication on the third line is mathematically exact but physically conditional on the stated coupling and the \(v\to\) compression/gravity identification.

## 6. Audit of the \(l_{\max}=11\), six-blocked-mode claim

### 6.1 The 144-to-11 step assumes what it needs

The identity

\[
\sum_{l=0}^{11}(2l+1)=144
\]

is true. What is not derived is that an FCC rhombic-dodecahedral cell has exactly 144 spherical-harmonic degrees of freedom, or that the graph walk count \({\rm NB}_6=144\) is the dimension of a continuum angular eigenmode space.

An infinite FCC lattice does not have only 144 modes. A finite cell also has infinitely many Laplacian eigenmodes unless a cutoff is separately imposed. Equating a six-step walk count, a kissing-number square, and a spherical-harmonic truncation is an identification, not a spectral theorem.

Therefore \(l_{\max}=11\) is an elementary consequence **conditional on choosing** \(N=144\) and on using a full-sphere angular basis. It is not presently a theorem that FCC dynamics imposes that cutoff.

### 6.2 The character table contradicts the prose

The thesis script [150_seven_eleven_harmonic_cap.py](../fresh_derivation/30_dimensional_reduction/150_seven_eleven_harmonic_cap.py) computes six occurrences:

| \(l\) | irrep |
|---:|:---|
| 3 | \(A_{2u}\) |
| 6 | \(A_{2g}\) |
| 7 | \(A_{2u}\) |
| 9 | \(A_{2u}\) |
| 10 | \(A_{2g}\) |
| 11 | \(A_{2u}\) |

But its own character vectors give

\[
\chi_{A_{2g}}(\sigma_d)=-1,
\qquad
\chi_{A_{2u}}(\sigma_d)=+1.
\]

Thus only the two \(A_{2g}\) occurrences are odd under \(\sigma_d\). The four \(A_{2u}\) occurrences are even under that reflection class. Chapter 9’s statement that all six \(A_{2g}\oplus A_{2u}\) modes are antisymmetric under the six \(\sigma_d\) reflections is inconsistent with the computation it cites.

### 6.3 A face orientation is not a mirror boundary

There is a second, independent geometric problem. For an FCC lattice with a nearest-neighbour vector proportional to \((1,1,0)\), the corresponding Voronoi face is a perpendicular bisector of the form

\[
x+y=c,\qquad c\ne0.
\]

The associated cubic reflection plane through the cell centre is

\[
x+y=0.
\]

They are parallel, but they are not the same plane. Oddness under reflection across \(x+y=0\) forces a function to vanish on \(x+y=0\), not on the offset face \(x+y=c\). Crystallographic notation \(\{110\}\) records a family of orientations; it does not make all parallel planes the fixed set of the same reflection.

Therefore even the two \(\sigma_d\)-odd \(A_{2g}\) modes are not shown to satisfy Dirichlet conditions on the actual rhombic faces.

### 6.4 No propagation kernel has been defined

The canonical Chapter 9 text claims

\[
b=\dim\ker(\text{propagation})=7.
\]

But there is presently no defined propagation operator, trace/gluing map on the twelve faces, boundary condition, radial eigenfunction, or kernel calculation. The added \([111]\) “time mode” is also an identification rather than a derived kernel vector.

The relevant Lean file [SevenElevenHarmonicCap.lean](lean/Framework/YangMills/SevenElevenHarmonicCap.lean) proves arithmetic identities:

\[
144=12^2,\quad 7=6+1,\quad 11-4=7,\quad144-7=137,
\]

plus related factorizations. It does not formalize \(O_h\), spherical harmonics, the FCC cell, reflections, boundary traces, or a propagation map. Its docstrings state the physical argument, but those statements are not in the theorem types.

Similarly, [LeechKissing.lean](lean/Framework/Cascade/LeechKissing.lean) proves

\[
196560=240\cdot7\cdot9\cdot13.
\]

It does not derive the Leech kissing number, define Navier–Stokes on the Leech lattice, or prove any regularity property.

### 6.5 Consequence for the Navier–Stokes claim

The current route

\[
144\to l_{\max}=11\to6+1\text{ blocked}
\to\text{generic 3D blowup}
\]

does not survive this audit as a theorem or as a complete mechanism. The character count itself is useful data; the boundary and propagation interpretation must be rebuilt.

A spiraling involution could define a dynamic selection rule, but it does not automatically repair the static face argument. It would be a new model, not a proof of the old one.

## 7. What does not transfer from the OpenAI result

### 7.1 No finite harmonic cap

OpenAI’s solution uses an arbitrarily fine continuum scale as \(t\to1\). It does not stop at \(l=11\). A fixed ultraviolet truncation generally regularizes a continuum PDE rather than forcing its singularity, because a finite Galerkin system is a finite-dimensional ODE as long as its coefficients stay smooth.

### 7.2 No Leech-lattice regularity conclusion

Rootlessness, transitivity of \({\rm Co}_0\), modularity of the Leech theta series, and the kissing number 196560 do not imply a Navier–Stokes regularity estimate. Ordinary continuum Navier–Stokes is more supercritical in higher spatial dimensions, not automatically smoother.

A graph- or lattice-valued analogue could behave differently, but it must first be defined. If it is finite-dimensional, its global regularity may be automatic and would not resolve the continuum PDE.

### 7.3 The photon is not a Navier–Stokes solution

Maxwell fields and incompressible viscous velocity fields obey different equations, constraints, scaling laws, and nonlinearities. The linearity of the photon mode is an analogy to a non-cascading channel, not evidence for a Navier–Stokes regularity theorem.

### 7.4 Inward spiral is not bulk compression

The OpenAI field is incompressible:

\[
\nabla\cdot u=0.
\]

The region of high velocity shrinks while fluid passes through and stretches; the material is not undergoing ordinary density compression. This should not be identified directly with the thesis’s negative-bulk-viscosity dimensional compression without a map between the two kinematics.

## 8. Concrete tests

### Test A — FCC sampling of the OpenAI profile

Choose an FCC lattice spacing \(a\), sample the OpenAI axisymmetric field on the lattice, and define discrete divergence, gradient, Laplacian, and advection operators. Compute

\[
\mathcal R_a
=
\partial_tu_a+(u_a\cdot\nabla_a)u_a
-\nu\Delta_au_a+\nabla_ap_a-f_a.
\]

The radial similarity length reaches the lattice scale when

\[
\ell_r\sim a
\quad\Longrightarrow\quad
1-t\sim a^2.
\]

This gives a clean prediction: a fixed lattice should track the continuum construction only until the radial core approaches one lattice spacing. After that, the lattice acts as a cutoff. This is a continuum-to-discrete breakdown test, not a proof that FCC causes the continuum singularity.

### Test B — cubic-irrep decomposition

Use the periodic-torus version and decompose the sampled velocity and quadratic stress under \(O_h\). Measure the \(A_{2g}\), \(A_{2u}\), \(T_{1u}\), and other components as the pulse frequency grows.

Questions:

- Does the stress concentrate in any \(A_2\) sector?
- Is \(l=11\) distinguished by the actual dynamics?
- Are face traces small for dynamical reasons rather than character labels?
- Does the \(T_{1u}\) channel remain linear or decouple?

A negative result would sharply separate the OpenAI mechanism from the thesis proposal.

### Test C — spiraling-flip covariance

Construct \(J_\phi\) and a flip-odd pulse pair on either a continuum cylinder or the Brandt state space. Compute the averaged covariance and its divergence. Determine whether two independently tunable pulse families span the radial/axial stress cone used by the OpenAI proof.

Minimum deliverables:

1. \(J_\phi^2=I\);
2. zero phase mean of the carrier;
3. nonzero positive/indefinite quadratic covariance;
4. divergence-free corrected velocity;
5. quantitative residual bound;
6. explicit map from flip rate to physical frequency and units.

Receipts 173–174 now complete items 1–3 on the finite Brandt space, with an important metric distinction: the involution is exact, the phase mean vanishes, and the positive stationary-metric covariance has two independently weightable output channels. In the ergosphere/Krein energy form those two outputs are a totally null plane, while their input–output completion has exact signature \((2^+,2^-)\). They do **not** yet produce a divergence-free continuum velocity, a residual bound, or physical units. Receipt 174 also shows that one phase in sine/cosine quadrature already activates both output channels. Receipt 175 rules out treating the two physical endpoints as independent tangents of the displayed one-parameter jitterbug; the two-channel lift must use the extra closure phase \(\chi\) or another explicitly defined elastic variable. Receipt 176 supplies the first exact complex-time Laplacian transport coefficient, \(z^3(\omega_1^2u+\omega_2^2v)/3\), with no mixed-rate term.

### Test D — phase dimension versus rung dimension

List the independent phases at the 8D, 16D, and 24D rungs. If the intended statement is “higher frequency means higher dimension,” define a measurable \(D(\omega)\) and show why the values are 8, 16, and 24.

First reconcile that proposed monotone law with Chapter 4’s present assignment of super-flip modes to \(d=16\) and sub-flip modes to \(d=24\). Possible outcomes are:

- reverse the old assignment;
- show that “super/sub” frequency and the proposed physical flip rate are different variables;
- replace a scalar \(D(\omega)\) with a phase-rank rule \(D=3+m\).

The cleaner bookkeeping is now:

\[
\text{phase-torus dimension}
\;\ne\;
\text{real quadrature rank}
\;\ne\;
\text{low-energy channel count}.
\]

The number of independent phases still measures synthetic torus dimension, but it does not by itself determine stress rank: one phase circle supplies both sine and cosine quadratures.

The exact Brandt calculation now supplies two diagnostics for this test:

\[
\Delta(\omega)^2=\varphi^{-2}+\omega^2
\]

measures the energy-scale effect of one locked flip rate, while the covariance rank measures the number of independently averaged phase directions. A proposed rung law should say explicitly which of these it uses.

The full determinant adds a third diagnostic: the dimension of the near-zero spectral subspace changes at \(\omega^2=165/29\). A serious rung interpretation should test whether analogous critical rates recur at the proposed \(8\)D, \(16\)D, and \(24\)D operators, rather than assigning dimensions from frequency order alone.

This can be checked using the existing cut-and-project/phason machinery. Frequency then controls motion **within** that space rather than determining its dimension by itself.

### Test E — repair or retract the blocked-mode paragraph

Before using \(144-7=137\) as a propagation count:

1. define the FCC cell boundary-value problem;
2. specify boundary conditions on all twelve offset faces;
3. compute actual eigenfunctions or boundary traces;
4. define the inter-cell transmission operator;
5. calculate its kernel;
6. prove any claimed dimension in Lean with geometric hypotheses in the theorem type.

Without these steps, retain \(144-7=137\) only as an arithmetic/framework identification.

### Test F — construct the Ward–Ricci–Krein covariant operator

Receipt 179 reduces the Goldstone-protection question to a finite locality problem. Starting from the exact total-weight Ricci tangent \(\dot W\), seek a local connection \(A_\rho\), a local Hamiltonian \(H(\rho)\), and a nondegenerate signed form \(K(\rho)\) satisfying, simultaneously,

\[
H(\rho)\mathbf1=0,
\qquad
\partial_\rho K-A_\rho^\dagger K-KA_\rho=0,
\qquad
\dot W_{ij}=W_{ij}(\bar\kappa_w-\kappa_{ij})
\]

up to the chosen normalization and with the correct \(\rho=0\) limits

\[
H(0)=3I-B,
\qquad
K(0)=MB.
\]

The first concrete candidates to test are:

1. \(H=D(W)-W\) with a connection chosen to transport the Brandt positive/negative subspaces;
2. a similarity-transformed Ward-normalized Hamiltonian whose stationary metric evolves with the row normalization;
3. a block connection on the Hopf/closure phase fiber that leaves the constant Eisenstein section horizontal while Ricci flow acts on the base.

The nonlocal benchmark is now explicit:

\[
H_{\rm cov}=P_K\frac{L+K^{-1}L^TK}{2}P_K.
\]

Any local candidate should be compared against its first-order spectrum and channel response. The pass criteria are exact: the Ward residual must vanish, the metric-compatibility residual must vanish, the inertia of \(K\) must remain \((8,7)\) before any surgery crossing, the off-support coupling count must fall from the benchmark value 172 to zero or to a physically specified finite range, and the two output channels of receipt 174 must remain distinguishable. A continuum interpretation should then state whether \(\chi\) is a target-space Goldstone phase, a Hopf-fiber coordinate, or an elliptic complex-time coordinate; these cannot be silently identified.

## 9. Suggested canonical wording

A safe replacement for the present Chapter 13 Navier–Stokes paragraph would be:

> OpenAI’s 2026 forced Navier–Stokes blowup construction gives a new comparison target for the framework. Its three-dimensional vortex concentrates unbounded velocity into a shrinking, bounded-energy core and uses shear-amplified oscillatory pulse covariances to generate a compensating quadratic stress. The framework already supplies transverse-shear/EM and longitudinal-compression/gravity branches, complex time \(z=a+ib\), a Kerr-ergosphere indefinite energy metric, and grand-canonical chemical potentials. On the finite Brandt space, a spiraling involution \(J_\phi=R_\phi J_0R_{-\phi}\) gives fast flip-odd carriers and two surviving flip-even output channels. Those outputs are null in the Krein energy form, while their input–output completion has signature \((2,2)\); the angular rate enters as a driven bias \(H_0-\dot\phi Q\). The symmetry makes the complex-time trace even in \(\dot\phi\), so the first response is quadratic, but \([B,Q]\ne0\), so the flow and phase do not factor and this is not yet an equilibrium conserved chemical potential. The displayed jitterbug \(v(t)\) itself has only one tangent direction; the missing two-channel lift should therefore use its complex closure phase, for example \(\delta(z)=\rho(\operatorname{Re}z)e^{i\omega\operatorname{Im}z}\). The explicit closure-to-Brandt and Brandt-to-continuum maps remain open. In particular, the earlier \(l_{\max}=11\) and seven-blocked-mode argument does not presently define a boundary propagation operator, and its \(A_{2u}\) reflection assignment requires correction.

The Goldstone-protection paragraph should additionally state:

> Gravity acts here as a Ricci/attractor deformation of the metric, not as an explicitly symmetry-breaking angular minimum. The photon is protected by the Ward condition \(H(\rho)\mathbf1=0\). The Chapter 4 total-edge-weight Ricci flow does not preserve this condition for the fixed-degree operator \(3I-W(\rho)\), but the degree-tracking weighted Laplacian \(D(W(\rho))-W(\rho)\) does so identically. A \(K\)-orthogonal projection of the \(K\)-symmetrized geometric Laplacian preserves both Ward and Krein identities and returns \(3I-B\) at zero depth, proving algebraic compatibility, but it is nonlocal on the Brandt graph. A round spherical factor can shrink under Ricci flow while retaining its angular isometries; a flat torus cannot be intrinsically squeezed by ordinary Ricci flow and requires an ambient, warped, Chern–Ricci, or graph-flow coupling. The closure phase, Hopf fiber, and elliptic complex-time torus are therefore kept distinct until an explicit map is supplied. The remaining problem is to build a local radial connection that preserves both the Ward kernel and the evolving Krein metric.

## 10. Status table

| Statement | Status after audit |
|---|---|
| OpenAI proves official alternatives C and D with smooth forcing | formalized theorem, not locally rebuilt here |
| The singular flow is an inward-spiraling, axially stretched vortex | theorem/construction in the OpenAI paper |
| Blowup can coexist with bounded energy | theorem/construction |
| Fast flip-odd fields can have nonzero even quadratic stress | elementary calculation / standard averaging principle |
| A spiraling involution \(J_\phi\) squares to the identity | elementary theorem |
| One independent phase adds one synthetic \(S^1\) coordinate | theorem-level reformulation |
| Higher frequency alone means higher dimension | not derived; requires a rung map |
| The \(13+2\) Brandt split admits a 26-parameter algebraic family of spiral generators | elementary linear algebra |
| The actual matrix has a minimal four-cell \(Q\) with \(WQW=-Q\) | exact computation |
| The active graph is \(P_4\), and bipartiteness selects \(Q\) up to sign | exact computation |
| Golden \(W\)-odd differences have exit rank 0; their even partners have exit rank 2 | exact computation |
| The chirality maps the Brandt photon directly to \(d_1+d_2\) in the golden sector | exact computation |
| The photon branch begins as \(-60\omega^2/913+O(\omega^4)\) | exact perturbative computation |
| Three internal edges wind at \(2\omega\), while six exit edges wind at \(\omega\) | exact computation |
| Static phase dressing changes the Brandt spectrum | false; it is exactly isospectral |
| The active flip rate opens a gap \(\sqrt{\varphi^{-2}+\omega^2}\) | exact computation |
| The two active flip rates preserve chiral symmetry iff \(\omega_1=\omega_2\) | exact computation |
| The full \(15\)-cell Hamiltonian has a second zero at \(\omega^2=165/29\) | exact computation; physical normalization open |
| Its one-phase and two-phase covariance ranks are respectively 2 and 4 at equal trace | exact computation |
| The exit map has exactly two disjoint \(W\)-even channels | exact computation |
| Those channels land on CM discriminants \((-11,-19)\) and \((-27)\) | exact Hecke-fingerprint computation |
| Locked phase gives output rank 1; independent phases give output rank 2 | exact computation |
| One common phase in quadrature also gives output rank 2 | exact computation |
| The attainable two-channel covariance is the PSD cone \(r,s\ge0,\ t^2\le rs\) | exact finite characterization |
| The thesis already defines transverse-shear/EM and longitudinal-compression/gravity channels | existing framework identification |
| The Brandt \(2+1\) support count aligns as \(u\to\) shear/EM and \(v\to\) compression/gravity | suggestive candidate, not a polarization count; explicit basis map open |
| The displayed jitterbug \(v(t)\) supplies two independent tangent directions at \(t=1\) | false; both endpoint displacements are collinear |
| Its normalized second moment contains a traceless shear tensor | false; it is exactly \(I_3/3\) for every \(t\) |
| Its first checked shape discriminator is \(A_4(t)=4(t^4-3t^2+1)\) | exact computation |
| The complex closure phase \(\chi\) provides the missing independent channel coordinate | proposed lift; coupling map still open |
| The thesis’s complex time splits as real decay/flow plus imaginary oscillation/cycle | existing framework construction |
| \(U(z,\omega)\) factors as \(e^{-z(3I-B)}e^{z\omega Q}\) | false because \([B,Q]\ne0\) |
| \(\operatorname{Tr}e^{-z((3I-B)-\omega Q)}\) is even in \(\omega\) for every complex \(z\) | exact consequence of \(WLW=L\), \(WQW=-Q\) |
| The first driven photon exit is \(z^3(\omega_1^2u+\omega_2^2v)/3\) | exact complex-time Taylor coefficient |
| A mixed \(\omega_1\omega_2\) channel appears at that order | false; its exact coefficient is zero |
| Exact \(U(1)\) closure symmetry gives a massless phase and selects two angular channels | first clause true; second false without anisotropy |
| A generic \(\kappa\rho^2\sin^2(\chi-\chi_0)\) anisotropy preserves a massless Goldstone | false; \(m_\chi^2=2\kappa\) |
| An analytic \(\kappa\rho^4\sin^4(\chi-\chi_0)\) anisotropy has two minima and zero quadratic phase mass | exact calculation; protection of the flatness is open |
| The positive kinetic functional of the moving involution equals \(E_{\rm flip}=\omega_1^2+\omega_2^2\) | exact theorem after the energy functional is defined |
| The involution energy is even under either flip-orientation reversal | exact theorem |
| The first complete output vector is \(z^3(\omega_1^2u+\omega_2^2v)/3+O(z^4)\) | exact complex-time theorem |
| The initial Ricci flow shrinks every \(\kappa=+1/3\) edge and grows every \(\kappa=-2/3\) edge | exact computation; factors \(-29/60\) and \(+31/60\) |
| The \(v=e_{13}\) Brandt channel is rigorously the continuum compression/gravity channel | not yet; framework identification |
| Flip energy is derived to multiply the Ricci vector field | not yet; explicit coupling postulate in receipt 180 |
| Under \(dW/d\tau=\gamma\omega_2^2\mathcal R(W)\), the geometric Laplacian keeps the photon massless | exact conditional theorem via \([D(W)-W]\mathbf1=0\) |
| The total-edge-weight Ricci tangent preserves \((3I-W)\mathbf1=0\) | false; \(\dot W\mathbf1\ne0\) exactly at first order |
| The degree-tracking weighted Laplacian \(D(W)-W\) preserves the photon Ward mode | exact identity for every weighted graph |
| The Ward-normalized Ricci tangent preserves the fixed row sums | exact, but it is not the Chapter 4 total-weight tangent |
| The two Ricci tangents differ by \(\operatorname{diag}(\kappa_i^{\rm local}-\bar\kappa_w)B\) | exact computation |
| A round \(S^2\) can shrink under unnormalized Ricci flow while its constant Laplace mode remains zero | exact continuum identity, \(R^2(s)=R_0^2-2s\) |
| Ordinary intrinsic Ricci flow squeezes a flat constant-metric \(T^2\) | false; its Ricci tensor is zero |
| Metric squeezing alone gives the target-space phase a mass | false while the \(\chi\mapsto\chi+c\) Ward symmetry remains exact |
| A squeezed circle keeps every Kaluza–Klein harmonic massless | false; only \(m=0\) stays zero, while \(\lambda_m=m^2/r^2\) for \(m\ne0\) |
| The actual Ricci flow preserves \(M W=W^TM\) and the co-moving form \(K=MW\) | exact at the tested symbolic tangent |
| \(D(W)-W\) is automatically self-adjoint in the simple signed form \(K=MW\) | false; exact rank-14 defect away from the regular point |
| The projected operator \(P_K[L+K^{-1}L^TK]P_K/2\) preserves Ward and Krein and reduces to \(3I-B\) | exact algebraic construction |
| That projected operator remains local on the Brandt graph | false; 172 directed off-support entries at symbolic first order |
| The present corpus has a local operator that preserves total-weight Ricci flow, Ward, and the evolving Brandt Krein form simultaneously | no; this is the narrowed covariant-flow problem |
| \(\omega_{1,2}^2=\Omega^2(1\pm\cos(\chi-\chi_0))/2\) partitions a fixed total rate between the channels | exact parametrization; dynamical selection open |
| The two-rate Laplacian determinant is \(36(29\omega_1^2\omega_2^2-132\omega_1^2+66\omega_1\omega_2-99\omega_2^2)\) | exact computation |
| Equal and opposite pair-rate signs have the same leading output stress | exact at cubic complex-time order |
| Equal and opposite signs have the same internal resonance | false; \(165/29\) versus \(297/29\) per-rate squared |
| A pure one-pair drive has a finite nonzero determinant resonance | false; both axis determinants are nonzero multiples of \(-\omega_i^2\) |
| The finite determinant directly supplies a symmetric two-minimum shear/compression potential | false; it is angularly asymmetric, and an effective-action prescription is still needed |
| The two bare output channels are null in the \(K=GB\) energy form | exact computation |
| Their four-dimensional input–output completion has Krein signature \((2^+,2^-)\) | exact computation |
| The flip rate enters the rotating frame as \(H_0-\dot\phi Q\) | exact algebraic chemical-potential form |
| This \(Q\) is an equilibrium conserved chemical charge | false for this generator: \(\operatorname{rank}[B,Q]=4\) |
| Its two graph channels are the OpenAI radial and axial stress channels | open identification |
| The Brandt dynamics select this \(Q\) physically | open; the time-arrow/chirality choice remains input |
| FCC has exactly 144 continuum harmonic modes | identification/assumption |
| All six \(A_{2g}\oplus A_{2u}\) modes are \(\sigma_d\)-odd | contradicted by the cited character table |
| \(\sigma_d\)-oddness forces zeros on FCC Voronoi faces | false without an additional boundary construction |
| The propagation kernel has dimension seven | not defined or proved |
| OpenAI validates \(l_{\max}=11\) as the blowup cause | no |
| A 24D Leech Navier–Stokes analogue is globally smooth | open/undefined |
| Photon propagation proves the Leech interpretation | analogy only |

## 11. Bottom line

The OpenAI paper does not confirm the thesis’s existing finite-cap or Leech claims. It does, however, reveal a better research direction already latent in the corpus:

\[
\boxed{
\text{Kerr ergosphere/Krein interface}
\;+\;
\text{existing shear--compression channels}
\;+\;
\text{complex time }(a+ib)
\;+\;
\text{spiraling involutive flip}
\;+\;
\text{driven chemical-potential phase}
\;+\;
\text{quadratic transported stress}
}
\]

The key refinement to the user’s proposal is now an exact three-way split:

> Flip rate is a velocity around the imaginary/cyclic direction of complex time and, in the rotating frame, a driven chiral chemical-potential bias. The real part of complex time controls decay or defect amplitude. In the isolated golden Brandt sector, a higher locked rate opens a larger chiral spectral gap; more independently averaged phases increase internal covariance rank; unequal rates break the exact chiral lock. After coupling back to the full graph, an exact mode reopens at \(\omega^2=165/29\). The exit map has a two-cell and a one-cell channel whose support count is compatible with, but does not prove, the thesis’s transverse-shear/EM and longitudinal-compression/gravity assignment. One phase in quadrature already activates both. The outgoing pair is Krein-null at the ergosphere interface, while its input–output completion straddles two positive and two negative energy directions. The displayed jitterbug coordinate alone has only one tangent; complex time and the closure angle supply the candidate lift. None of these operations alone increases the underlying matrix dimension, and the flip generator is not a conserved equilibrium charge, but the construction now gives distinct, measurable spectral, complex-time, phase-rank, channel, and energy-signature data.

That construction is close enough to the OpenAI pulse mechanism to be testable and different enough from the current \(l=11\) argument to avoid inheriting its boundary-mode problems.

The Ricci/Ward correction supplies the protection mechanism that the static two-minimum discussion lacked. The right picture is not “gravity adds an angular anisotropy but the photon somehow stays Goldstone.” It is

\[
\boxed{
\text{Ricci/gravity changes the radial and metric data}
\quad\text{while}\quad
H(\rho)\mathbf1=0
\text{ protects the phase/gauge orbit.}
}
\]

On the discrete graph, this identity is automatic for \(D(W)-W\), not for \(3I-W\) once the total-weight Ricci flow splits the row sums. On the continuum side, a round sphere may shrink without losing rotational symmetry, whereas a flat torus requires an additional collapse mechanism. Krein sign remains essential for the energy decomposition, but it is not a substitute for the Ward identity. Receipt 179 proves that a Ward- and Krein-compatible operator exists by exact projection and symmetrization, then exposes the physical gap: the resulting operator is dense. The remaining task is therefore exact and local—construct a finite-range radial connection that carries the \((8,7)\) signed form while keeping the Eisenstein/photon section in the kernel throughout the Ricci flow.

## 12. The gravity-labelled \(q=7\) operator, the \(8\to3+1\) projection, and the field equation

This section records the direct response to the proposal that gravity may involve different \(q\)'s and that the observed theory may be a projection

\[
8D\longrightarrow 3+1D\longrightarrow \text{smaller effective sectors}.
\]

The proposal contains a real structural insight, but the notation has to be separated before it can be tested. The earlier receipts used capital \(Q_1,Q_2\) for two chiral generators. Chapter 11 uses lowercase \(q\in\{2,3,5,7\}\) for Hecke degrees. These are different mathematical objects.

The new exact receipt is:

- `11_qm_brandt_arithmetic/sage/181_gravity_q7_projection_audit.sage`;
- `11_qm_brandt_arithmetic/sage/_out/181_gravity_q7_projection_audit.json`;
- 63 exact checks pass after the final run.

### 12.1 Four objects that must not be conflated

On the level-167 Brandt module \(V\cong\mathbb Q^{15}\), define

\[
B_q=T_q\big|_{\operatorname{BrandtModule}(167)},
\qquad q\in\{2,3,5,7\},
\]

and let \(W=T_{167}\) be the Atkin--Lehner involution. The two capital-\(Q\) operators are

\[
Q_1=\operatorname{diag}(0,0,0,0,1,0,-1,0,0,0,0,0,0,0,0),
\]

\[
Q_2=\operatorname{diag}(0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0).
\]

They obey

\[
WQ_aW=-Q_a,
\qquad
Q_1Q_2=0.
\]

The relevant objects are therefore:

| object | exact role | thesis reading |
|---|---|---|
| \(B_2\) | 3-regular base Hecke operator | active Ricci-flow substrate; \(H=3I-B_2\); four-derivative QG operator \(H^2\) |
| \(B_3\) | 4-regular Hecke operator | strong scale; the separate Weyl--Ricci scalar calibration is Ricci-flat here |
| \(B_7\) | 8-regular Hecke operator | force frequency labelled gravity; positive mean Ollivier curvature; mostly binding bridge curvatures |
| \(Q_1,Q_2\) | \(W\)-odd diagonal chiral generators | two driven flip rates / rotating-frame chemical potentials |
| \(R_{ES}\) | rank-4 golden linear map from \(K^8\) to \(K^4\) | Elser--Sloane \(E_8\to H_4\) projection |
| \(D_4\) root graph | 24-vertex 8-regular graph | a route from the 24 roots to an FCC subset after dropping a coordinate |

Thus “gravity uses different \(q\)'s” has a precise version: different pieces of the framework's gravitational narrative live at different members of one commuting Hecke family. It is not correct to replace that statement by \(Q_1=2\), \(Q_2=7\), or to identify a chiral generator \(Q_a\) with a Hecke operator \(B_q\).

### 12.2 What the gravity and field-equation chapters actually say

The canonical Chapter 11 text makes four distinctions that are essential here.

First, §11.6.7 calls \(q=7\) the gravity frequency. Its exact graph data are

\[
B_7\mathbf 1=8\mathbf 1,
\qquad
\operatorname{Tr}B_7=14,
\]

with 39 undirected edges and mean Ollivier curvature approximately \(+0.167\). The chapter explicitly says that \(B_7\) does **not** produce the \(15=12+3\) surgery. In its interpretation, the \(q=7\) condensate is already past collapse.

Second, the actual topology-changing Ricci flow is run on \(B_2\). Its exact initial mean curvature in the convention of receipt 180 is

\[
\bar\kappa=-\frac3{20},
\]

and its positive-curvature bridge edges shrink. This is the graph process that produces the twelve-cell core plus three shed cells.

Third, §11.6.8e calls

\[
H^2=(3I-B_2)^2
\]

the finite four-derivative quantum-gravity operator. So the object called “quantum gravity” there is again built from \(B_2\), not from \(B_7\).

Fourth, §11.6.8d states that the sourced continuum field equation

\[
G_{\mu\nu}=8\pi G T_{\mu\nu}
\]

remains open. The exact lattice theorem currently available is narrower:

> A fixed point of the normalized Ollivier--Ricci weight flow has one curvature \(\Lambda\) on every live edge, hence satisfies the graph analogue \(\operatorname{Ric}=\Lambda g\). The computed twelve-cell core reaches such a fixed point with \(\Lambda\approx-0.2176131078\).

That is a vacuum Einstein-with-cosmological-constant statement about the fixed point. It is not yet a sourced Einstein tensor equation, a continuum limit, or a derivation of \(8\pi G\).

The local source probes in the chapter do not close this gap. The original \(G(v)\)-versus-\(T(v)\) correlation was negative and was later withdrawn as a field-equation test because the proposed spectral density reduces by completeness to a self-loop statistic. The occupation-weighted diagonal has the same small-hopping degeneracy. The Hellmann--Feynman edge response is exact, but its correlation with edge curvature is weak. These are valuable negative results because they prevent a false claim that the sourced field equation already exists on the fifteen-cell graph.

### 12.3 Every Hecke frequency preserves the involutive parity split

For every tested \(q\in\{2,3,5,7\}\), receipt 181 proves

\[
B_q\mathbf1=(q+1)\mathbf1,
\qquad
[B_q,W]=0,
\qquad
GB_q=B_q^TG,
\]

where \(G\) is the positive Brandt weight metric.

Because \(B_q\) commutes with \(W\), it preserves the \(W\)-even and \(W\)-odd sectors. Let

\[
o_1=e_4-e_6,
\qquad
o_2=e_7-e_8
\]

be the two local odd vectors, and let \(P_{\mathrm{out}}\) project off the four active cells. Then the receipt proves, separately for all four \(q\),

\[
P_{\mathrm{out}}B_qo_1=0,
\qquad
P_{\mathrm{out}}B_qo_2=0.
\]

This is the parity mechanism behind the delayed output. A single \(Q_a\) insertion takes the photon from even to odd; a commuting \(B_q\) cannot then land it on a \(W\)-fixed outside cell. A second \(Q_a\) insertion restores even parity, permitting output only at cubic complex-time order.

### 12.4 The exact \(q=7\) complex-time output is new, and it is not the \(q=2\) channel plane

For each Hecke degree define the driven operator

\[
H_q=(q+1)I-B_q-\omega_1Q_1-\omega_2Q_2.
\]

Starting from the constant photon section \(\mathbf1\), the outside component satisfies

\[
P_{\mathrm{out}}H_q\mathbf1=0,
\qquad
P_{\mathrm{out}}H_q^2\mathbf1=0
\]

for all four \(q\)'s. The first nonzero term of

\[
P_{\mathrm{out}}e^{-zH_q}\mathbf1
\]

is \(-z^3P_{\mathrm{out}}H_q^3\mathbf1/3!\). There is no mixed \(\omega_1\omega_2\) coefficient at that order for any of the four frequencies.

Using zero-based Brandt-cell indices, the complete exact cubic coefficients are:

\[
q=2:\qquad
\frac{z^3}{3}\left[
\omega_1^2(e_3+e_5)+\omega_2^2e_{13}
\right],
\]

\[
q=3:\qquad
\frac{z^3}{3}\left[
\omega_1^2(e_1+e_{12})
+\omega_2^2(e_2+e_5+e_9)
\right],
\]

\[
q=5:\qquad
\frac{z^3}{3}\left[
\omega_1^2(e_1+e_9+e_{10}+3e_{11}+e_{14})
+\omega_2^2(2e_0+e_2+e_9+e_{12}+e_{13})
\right],
\]

\[
\boxed{
q=7:\qquad
\frac{z^3}{3}\left[
\omega_1^2(e_2+e_5+e_{10}+e_{13}+e_{14})
+\omega_2^2(e_1+e_3+e_{13}+e_{14})
\right].
}
\]

Each \(q\) therefore supplies a rank-2 response plane, but the response plane changes with the Hecke frequency.

For \(q=2\), the plane is

\[
\mathcal C_2=\operatorname{span}\{e_3+e_5,e_{13}\}.
\]

For the gravity-labelled frequency \(q=7\), it is

\[
\mathcal C_7=\operatorname{span}\{
e_2+e_5+e_{10}+e_{13}+e_{14},
e_1+e_3+e_{13}+e_{14}
\}.
\]

The exact rank calculation is

\[
\dim\mathcal C_2=2,
\qquad
\dim\mathcal C_7=2,
\qquad
\dim(\mathcal C_2+\mathcal C_7)=4.
\]

Hence

\[
\boxed{\mathcal C_2\cap\mathcal C_7=\{0\}.}
\]

This is stronger than a support comparison. Although some cell indices occur in both formulas, the two response subspaces are linearly independent. The earlier assignment of \(e_{13}\) as the one-cell “compression/gravity” output was only a proposed physical reading of the \(q=2\) response. The actual \(q=7\) operator does not preserve that output channel; it produces a broader and independent pair.

This suggests a refined interpretation:

- the two \(Q_a\) rates are the two local involutive drives;
- each Hecke frequency transports their quadratic energy into its own pair of channels;
- “gravity at \(q=7\)” is a distinct transport image, not simply the second \(q=2\) channel.

### 12.5 \(B_7\) is distinct from \(Q_1,Q_2\), but it is not algebraically independent of \(B_2\)

The new computation also finds an exact polynomial relation

\[
B_7=p(B_2)
\]

on this particular fifteen-dimensional module. With coefficients listed from degree zero through degree fourteen,

\[
\begin{aligned}
p(t)={}&\frac{257623}{150524}
-\frac{18888341}{451572}t
+\frac{46892339}{1354716}t^2
+\frac{18270583}{112893}t^3\\
&-\frac{7668391}{61578}t^4
-\frac{14672213}{61578}t^5
+\frac{92546281}{677358}t^6
+\frac{104855801}{677358}t^7\\
&-\frac{48157361}{677358}t^8
-\frac{16196638}{338679}t^9
+\frac{720391}{37631}t^{10}
+\frac{1026503}{150524}t^{11}\\
&-\frac{3417145}{1354716}t^{12}
-\frac{488771}{1354716}t^{13}
+\frac{86431}{677358}t^{14}.
\end{aligned}
\]

This high-degree interpolation polynomial is not offered as a fundamental physical law. Its exact significance is that, on the finite level-167 representation, \(B_7\) carries no eigenbasis independent of \(B_2\). It is a different spectral function of the same commuting arithmetic substrate.

In particular,

\[
[B_2,B_7]=0,
\qquad
[(3I-B_2)^2,B_7]=0.
\]

Thus the \(q=7\) gravity-labelled operator preserves every spectral sector of the four-derivative quantum-gravity operator \(H^2=(3I-B_2)^2\).

This is a mathematically clean version of “gravity is different \(q\)'s”: the different \(q\)'s are commuting spectral views of one finite substrate, not unrelated forces pasted onto separate spaces.

### 12.6 The exact \(15\to8\) doorway is the positive Krein sector

The dimensionally meaningful link to the Elser--Sloane map is not

\[
B_7\stackrel?=D_4.
\]

It begins with the signed Brandt form

\[
K=GB_2.
\]

Receipt 181 proves by exact rational quadratic-form reduction that \(K\) is symmetric, nondegenerate, and has inertia

\[
\boxed{\operatorname{sig}(K)=(8^+,7^-).}
\]

Let \(E_+\subset V_{\mathbb R}\) be the positive spectral sector of the \(G\)-self-adjoint operator \(B_2\). Then

\[
\dim E_+=8.
\]

Because \(B_7\) commutes with \(B_2\),

\[
B_7(E_+)\subseteq E_+.
\]

Moreover,

\[
KB_7=B_7^TK,
\]

so \(B_7\) is self-adjoint for the \(B_2\)-Krein form as well.

This gives the first rigorous part of a projection chain:

\[
\boxed{
V_{15}
\longrightarrow
E_+\;(\dim=8)
\longrightarrow
\text{candidate }E_8\text{ coordinates}
\longrightarrow
H_4\;(\dim=4).
}
\]

The first arrow is the positive spectral/Krein selection. It is intrinsic to the Brandt data. The last arrow can be the Elser--Sloane projection. The middle arrow is currently missing.

Specifically, one needs a canonical isometry or lattice map

\[
U:E_+\longrightarrow K^8
\]

that does more than match dimension. It must transport the Brandt metric or an explicitly defined integral lattice to the \(E_8\) Gram structure. Without \(U\), identifying the eight positive modes with eight \(E_8\) coordinates is a choice of frame, not a theorem.

### 12.7 The exact Elser--Sloane map really is \(8\to4\)

Let \(K=\mathbb Q(\varphi)\), with \(\varphi^2-\varphi-1=0\), and use the matrix already present in the substrate chapter:

\[
R_{ES}=
\begin{pmatrix}
1&\varphi&0&-1&\varphi&0&0&0\\
\varphi&0&1&\varphi&0&-1&0&0\\
0&1&\varphi&0&-1&\varphi&0&0\\
0&0&0&0&0&0&\varphi^2&\varphi^{-1}
\end{pmatrix}.
\]

The exact checks give

\[
\operatorname{rank}R_{ES}=4,
\qquad
\dim\ker R_{ES}=4,
\]

and

\[
R_{ES}R_{ES}^T=(4+2\varphi)I_4=(5+\sqrt5)I_4.
\]

Thus its rows are mutually orthogonal and have one common squared norm. The associated normalized projector in eight dimensions is

\[
\Pi_4=R_{ES}^T(R_{ES}R_{ES}^T)^{-1}R_{ES},
\]

with

\[
\Pi_4^2=\Pi_4,
\qquad
\operatorname{rank}\Pi_4=4.
\]

This part is rigorous finite geometry: four dimensions are retained and four are sent to the perpendicular/kernel sector.

It does **not** by itself produce Lorentz signature. \(R_{ES}\) is a Euclidean golden projection into a four-dimensional \(H_4\) block. Declaring a decomposition

\[
K^4=K^3\oplus K^1
\]

and calling the last coordinate time is extra structure. The coordinate projectors

\[
P_3=\operatorname{diag}(1,1,1,0),
\qquad
P_t=\operatorname{diag}(0,0,0,1)
\]

do satisfy

\[
P_3+P_t=I_4,
\qquad
P_3P_t=0,
\qquad
\operatorname{rank}P_3=3,
\qquad
\operatorname{rank}P_t=1,
\]

but these identities only verify a chosen \(3+1\) splitting. The canonical chapter correctly labels its physical space/time reading as an identification. Its cited Lorentzian extension through

\[
\mathbb{II}_{9,1}=E_8\oplus\mathbb{II}_{1,1}
\]

is the mathematically relevant route if one wants an actual \(3+1\) Lorentzian quasicrystal rather than a Euclidean \(4=3+1\) coordinate label.

Further maps

\[
K^3\to K^2\to K^1
\]

can of course be written with ranks \(2\) and \(1\). Receipt 181 verifies a nested rank chain

\[
8\to4\to3\to2\to1.
\]

What it does not prove is that gravity dynamically selects these later kernels. A coordinate drop is a projection; a physical dimensional collapse requires an energy, flow, instability, constraint, or quotient that chooses it.

### 12.8 The tempting \(B_7\leftrightarrow D_4\) bridge fails except for the constant mode

Both \(B_7(167)\) and the adjacency graph on the 24 roots of \(D_4\) are 8-regular. That is the numerical match already noticed in the thesis. Receipt 181 tests the full equivariant statement.

The \(D_4\) adjacency spectrum is

\[
8^1,\quad 4^4,\quad 0^9,\quad(-2)^8,\quad(-4)^2,
\]

so

\[
\chi_{D_4}(t)=(t-8)(t-4)^4t^9(t+2)^8(t+4)^2.
\]

By contrast,

\[
\begin{aligned}
\chi_{B_7}(t)={}&t^{15}-14t^{14}+2t^{13}+668t^{12}-1670t^{11}-11298t^{10}
+38928t^9\\
&+83002t^8-349690t^7-264128t^6+1388129t^5+360212t^4\\
&-2451540t^3-213734t^2+1562055t+62280.
\end{aligned}
\]

Their exact common characteristic factor is only

\[
\gcd(\chi_{B_7},\chi_{D_4})=t-8.
\]

The decisive test solves the complete linear system

\[
A_{D_4}F=FB_7,
\qquad
F\in\operatorname{Mat}_{24\times15}(\mathbb Q).
\]

The solution space has dimension one, and its nonzero basis map has rank one. Therefore every equivariant map between these two displayed graph representations factors through their shared Perron/constant mode.

\[
\boxed{
\dim\operatorname{Hom}_{B_7,D_4}=1,
\qquad
\operatorname{rank}F=1\text{ for }F\ne0.
}
\]

So \(B_7\) does not project onto the \(D_4\) graph dynamics in any nontrivial linear-equivariant way. Shared 8-regularity is a valence coincidence or calibration, not an operator bridge.

The separate coordinate fact remains true: dropping the fourth coordinate of the 24 \(D_4\) roots produces 18 distinct points in \(\mathbb R^3\), of which 12 are the FCC face-diagonal set. Thus “\(D_4\to\) FCC” means selecting that 12-point subset after projection; it is not a bijection of the full 24-root system with the cuboctahedron.

### 12.9 What the exact field-equation chain would have to be

The presently justified chain is

\[
\begin{array}{ccccc}
V_{15}
&\xrightarrow{\text{positive Krein sector}}&
E_+\;(8D)
&\xrightarrow{\;U\;\text{ missing}}&
K^8\\[4pt]
&&&&\downarrow R_{ES}\\[-2pt]
&&&&K^4.
\end{array}
\]

The field-equation problem adds dynamics to this kinematic diagram. At minimum one needs the following four statements.

1. **A canonical eight-dimensional lattice identification.** Construct \(U:E_+\to K^8\) and prove that it carries a specified Brandt bilinear/integral structure to the \(E_8\) lattice structure. Merely choosing eight basis vectors is insufficient.

2. **A dynamical intertwiner.** Let

\[
\widetilde B_7=UB_7|_{E_+}U^{-1}.
\]

For the \(H_4\) and perpendicular blocks to be dynamically meaningful, one needs at least

\[
[\Pi_4,\widetilde B_7]=0
\]

or a controlled off-diagonal term with a derived suppression law. Equivalently, one could seek a four-dimensional operator \(\mathcal B_4\) satisfying

\[
R_{ES}\widetilde B_7=\mathcal B_4R_{ES}.
\]

Nothing currently in the corpus supplies this equation.

3. **A Lorentzian metric and stress tensor.** The Euclidean four-dimensional output must be replaced or extended by a space carrying \(\eta=\operatorname{diag}(-1,1,1,1)\), together with a defined local or coarse-grained \(T_{\mu\nu}\). The Krein sign is a promising source of indefinite structure, but an \((8,7)\) form is not automatically a \((1,3)\) spacetime metric.

4. **A projection-compatible curvature equation.** The exact graph result is the fixed-point condition

\[
\kappa_e=\Lambda
\quad\text{on every live edge}.
\]

One must show that the chosen coarse-graining sends this condition to

\[
\operatorname{Ric}(g)=\Lambda g
\]

and, with matter included, sends a nondegenerate graph source to

\[
G_{\mu\nu}+\Lambda g_{\mu\nu}=8\pi G T_{\mu\nu}.
\]

The existing source candidates collapse to self-loop data and do not yet perform this job.

The Ward identity should be imposed throughout this chain. For every Hecke degree,

\[
L_q=(q+1)I-B_q
\]

obeys

\[
L_q\mathbf1=0.
\]

For a flowing weighted graph the safe version is

\[
L(W)=D(W)-W,
\qquad
L(W)\mathbf1=0.
\]

This protects the constant gauge/Goldstone mode under compression. But it is a conservation identity, not the Einstein equation. The field equation determines how geometry responds to energy; the Ward identity determines which gauge direction must remain null. Both are needed, and neither substitutes for the other.

### 12.10 The strongest conclusion now justified

The user's proposed direction survives in a sharper form:

\[
\boxed{
15
\xrightarrow{\text{Krein }8^+}
8
\xrightarrow{R_{ES}}
4
\xrightarrow{\text{Lorentzian split}}
3+1
}
\]

is a viable research architecture. Two of its pieces are exact:

- the \(15\to8\) positive-Krein dimension;
- the rank-4 golden \(8\to4\) projection.

The \(q=7\) gravity operator is compatible with the first step because it preserves the \(B_2\) spectral/Krein sectors. It also carries a genuinely distinct pair of quadratic complex-time response channels.

What is not yet exact is the glue:

\[
\boxed{
U:E_+\to E_8,
\qquad
R_{ES}UB_7=\mathcal B_4R_{ES}U,
\qquad
\mathcal C(\kappa_e=\Lambda)\Rightarrow
G_{\mu\nu}+\Lambda g_{\mu\nu}=8\pi GT_{\mu\nu}.
}
\]

The direct \(B_7\to D_4\) shortcut has now been ruled out beyond the shared constant mode. That negative result identifies the correct next target: construct the \(8^+\) Brandt-to-\(E_8\) lattice map \(U\), then test whether the Elser--Sloane projector reduces the \(q=7\) dynamics while the degree-tracking Ward operator remains null. If that succeeds, the thesis will have an actual operator-level dimensional reduction. If it fails, the current \(8\to3+1\) claim remains a geometric identification rather than a derived gravitational field equation.

## 13. Bringing the projection home: the exact field-of-definition obstruction

Receipt 182 performs the next test proposed at the end of §12. It changes the conclusion in an important way:

\[
\boxed{
\text{The real }8^+\text{ sector exists, but it is not a }
\mathbb Q(\varphi)\text{-rational Hecke submodule.}
}
\]

Consequently the tentative \(15\to8\to4\) chain of §12 cannot be a static linear Hecke-equivariant projection over the golden field used by the Elser--Sloane map. The diagram remains meaningful only if the dimensional reduction is nonlinear, flow-dependent, or symmetry-breaking.

The complete new receipt is:

- 11_qm_brandt_arithmetic/sage/182_e8_bridge_and_field_equation_obstruction.sage;
- 11_qm_brandt_arithmetic/sage/_out/182_e8_bridge_and_field_equation_obstruction.json;
- 35 exact checks pass.

### 13.1 The exact factorization of \(B_2\)

The characteristic and minimal polynomials of \(B_2(167)\) are equal and squarefree. Over \(\mathbb Q\),

\[
\chi_{B_2}(t)
=(t-3)(t^2+t-1)F_{12}(t),
\]

where

\[
\begin{aligned}
F_{12}(t)={}&t^{12}-2t^{11}-17t^{10}+33t^9+103t^8-189t^7\\
&-277t^6+447t^5+363t^4-433t^3-205t^2+120t+9.
\end{aligned}
\]

The degree-12 factor is irreducible over \(\mathbb Q\). Therefore the rational Brandt module has the exact primary decomposition

\[
\boxed{15=1+2+12.}
\]

The one-dimensional component is the Eisenstein photon, the two-dimensional component is the golden orbit-a sector, and the twelve-dimensional component is the wild orbit-b sector.

Now extend scalars to

\[
K=\mathbb Q(\varphi),
\qquad
\varphi^2-\varphi-1=0.
\]

The golden quadratic splits, but the wild polynomial remains irreducible:

\[
\chi_{B_2,K}(t)
=(t-3)(t-\varphi+1)(t+\varphi)F_{12}(t).
\]

Thus the exact \(K[t]\)-module decomposition is

\[
\boxed{15=1+1+1+12.}
\]

The degree-12 factor has twelve real roots: six positive and six negative. The positive Krein sector therefore consists of

\[
1\text{ photon}
+1\text{ positive golden root}
+6\text{ selected positive roots of }F_{12},
\]

giving

\[
1+1+6=8.
\]

But selecting the six positive roots from one irreducible twelve-root Galois orbit is not defined over \(K\). It is a real-ordering operation, not an algebraic submodule over the golden field.

That is why the signature calculation gives a real \(8+7\) split while the algebraic factorization does not give an \(8+7\) decomposition.

### 13.2 The exact factorization of the gravity-labelled \(B_7\)

The same obstruction is present in \(B_7\). Over \(\mathbb Q\),

\[
\chi_{B_7}(t)
=(t-8)(t^2+5t+5)G_{12}(t),
\]

where

\[
\begin{aligned}
G_{12}(t)={}&t^{12}-11t^{11}+4t^{10}+335t^9-965t^8-2308t^7\\
&+11629t^6-1491t^5-39468t^4+30443t^3\\
&+38438t^2-37689t-1557.
\end{aligned}
\]

Over the golden field,

\[
\chi_{B_7,K}(t)
=(t-8)(t-\varphi+3)(t+\varphi+2)G_{12}(t),
\]

and \(G_{12}\) remains irreducible.

The minimal polynomial again equals the characteristic polynomial. Hence \(B_7\), like \(B_2\), has only the simple algebraic components

\[
1,\quad1,\quad1,\quad12
\]

over \(K\).

### 13.3 The invariant-dimension theorem

Because the minimal polynomials are squarefree and every irreducible factor occurs once, every invariant \(K\)-subspace is a direct sum of the four simple primary components. Its dimension must therefore be a subset sum of

\[
\{1,1,1,12\}.
\]

The complete list is

\[
\boxed{
\{0,1,2,3,12,13,14,15\}.
}
\]

Neither \(8\) nor \(4\) occurs.

This proves four negative statements at once:

\[
\boxed{
\begin{aligned}
&\text{no }B_2\text{- or }B_7\text{-invariant }8D\text{ subspace over }K,\\
&\text{no }B_2\text{- or }B_7\text{-invariant }4D\text{ subspace over }K,\\
&\text{no rank-}8\text{ equivariant quotient, because an invariant }7D\text{ kernel is impossible},\\
&\text{no rank-}4\text{ equivariant quotient, because an invariant }11D\text{ kernel is impossible}.
\end{aligned}
}
\]

Therefore there cannot be a \(K\)-linear isomorphism

\[
U:E_+\longrightarrow K^8
\]

with \(E_+\) an algebraic Hecke submodule, because that \(E_+\) does not exist over \(K\).

There also cannot be any rank-four linear map

\[
F:K^{15}\longrightarrow K^4
\]

and four-dimensional operator \(\mathcal B_4\) satisfying

\[
FB_7=\mathcal B_4F
\]

with \(F\) surjective. Such a map would have an invariant eleven-dimensional kernel, and eleven is absent from the permitted list.

This is stronger than failure to find a convenient basis. It is an exact field-of-definition obstruction.

Over a full real splitting field one can select eight positive eigenvectors and identify them with \(\mathbb R^8\), but that construction:

- breaks the Galois orbit of \(F_{12}\);
- is not defined over \(\mathbb Q(\varphi)\);
- does not produce an integral \(E_8\) lattice;
- depends on eigenvector ordering, signs, and normalization;
- does not provide a canonical arithmetic projection.

### 13.4 Audit of the older “rotation matrix carries the Brandt spectrum” claim

The older substrate receipt 04_substrate/sage/15_elser_sloane_rotation_brandt_spectrum.sage observes that the Elser--Sloane matrix has entries

\[
\{-1,0,\varphi-1,1,\varphi,\varphi+1\}.
\]

Receipt 182 substitutes each entry into the exact characteristic polynomial of \(B_2\).

Only

\[
\varphi-1=\frac1\varphi
\]

is literally an eigenvalue of \(B_2\). If equality up to sign is allowed, then \(\varphi\) also matches because \(-\varphi\) is the other golden eigenvalue.

The complete exact result is:

| Elser--Sloane entry | eigenvalue of \(B_2\)? | eigenvalue up to sign? |
|---|---:|---:|
| \(-1\) | no | no |
| \(0\) | no | no |
| \(\varphi-1\) | yes | yes |
| \(1\) | no | no |
| \(\varphi\) | no | yes |
| \(\varphi+1=\varphi^2\) | no | no |

The units, zero, and \(\varphi^2\) may occur elsewhere in the framework, but they are not eigenvalues of \(B_2\). Therefore:

\[
\boxed{
\text{the projection matrix shares the golden pair with the Brandt spectrum,
but is not “built from the Brandt spectrum” in the operator sense.}
}
\]

Entry coincidence is a spectral fingerprint or motivation. It is not the missing map \(U\), not a conjugacy, and not an intertwiner.

### 13.5 The existing \(240=15\times16\) root partition does not supply \(U\)

The corpus also contains a specific greedy partition of the 240 \(E_8\) roots into fifteen independent classes of sixteen roots. Receipt 182 reconstructs the roots and partition exactly with the current full fifteen-dimensional Brandt module.

Every class contains sixteen roots, and every class is independent in the root graph. The inter-class adjacency matrix is exactly

\[
\boxed{
M_{E_8}=64(J_{15}-I_{15}).
}
\]

Every two distinct classes have exactly 64 connecting root edges. Hence

\[
\operatorname{spec}(M_{E_8})
=\{896^1,(-64)^{14}\}.
\]

The coupling is maximally uniform. By comparison, \(B_2\) is nonuniform, has row sum \(3\), and has irreducible spectral degrees \(1+2+12\).

Thus this root partition proves a beautiful count,

\[
240=15\times16,
\]

but not the Brandt dynamics. It is a combinatorial correspondence between the number of classes and the Brandt dimension, not a linear operator correspondence.

### 13.6 The natural \(q=7\) channel stress is exact

Receipt 181 found the gravity-frequency cubic response

\[
\frac{z^3}{3}
\left[
\omega_1^2a+\omega_2^2b
\right],
\]

with

\[
a=e_2+e_5+e_{10}+e_{13}+e_{14},
\qquad
b=e_1+e_3+e_{13}+e_{14}.
\]

Absorb the common \(1/3\) into the channel columns:

\[
c_1=\frac a3,
\qquad
c_2=\frac b3,
\qquad
C=(c_1\ c_2).
\]

The most direct quadratic stress made from these transported amplitudes is

\[
T_{\mathrm{ch}}=CC^T.
\]

This object has exact properties:

\[
\boxed{
T_{\mathrm{ch}}\succeq0,
\qquad
\operatorname{rank}T_{\mathrm{ch}}=2,
\qquad
\operatorname{Tr}T_{\mathrm{ch}}=1,
\qquad
WT_{\mathrm{ch}}W^T=T_{\mathrm{ch}}.
}
\]

Its diagonal density is

\[
\operatorname{diag}T_{\mathrm{ch}}
=\frac19(0,1,1,1,0,1,0,0,0,0,1,0,0,2,2).
\]

This is a genuinely derived, normalized, positive rank-two stress candidate. It comes from the involution rates after transport through the actual gravity-labelled operator, rather than from an arbitrary diagonal function of \(B_2\).

### 13.7 But it does not satisfy the local scalar field equation

Receipt 182 recomputes the exact non-lazy Ollivier curvature of \(B_7\). Its mean edge curvature is

\[
\boxed{\bar\kappa_7=\frac16.}
\]

The unweighted per-vertex Ricci scalar is

\[
R_7=
\frac18(-3,1,3,4,17,4,17,14,14,2,10,-3,0,11,13).
\]

Using the same scalar Einstein convention as the existing Chapter 11 probe,

\[
G_7(v)=R_7(v)-\frac12\langle R_7\rangle,
\]

one obtains

\[
\begin{aligned}
G_7=\frac1{120}(&-97,-37,-7,8,203,8,203,158,158,\\
&-22,98,-97,-52,113,143).
\end{aligned}
\]

If a local scalar field equation of the form

\[
G_7(v)=\alpha+\beta\,T_{\mathrm{ch}}(v,v)
\]

held, the three columns

\[
\mathbf1,\quad\operatorname{diag}T_{\mathrm{ch}},\quad G_7
\]

would have rank at most two. Their exact rank is three. Therefore no such affine local field equation exists.

The numerical Pearson correlation is only

\[
\operatorname{corr}
\left(G_7,\operatorname{diag}T_{\mathrm{ch}}\right)
=0.1039799794\ldots.
\]

The off-diagonal test is weaker still. Only four of the 39 \(B_7\) graph edges carry nonzero entries of \(T_{\mathrm{ch}}\), and

\[
\operatorname{corr}
\left(\kappa_7(e),T_{\mathrm{ch}}(e)\right)
=0.0317697461\ldots.
\]

The corresponding affine edge-column rank is also three.

So the new stress candidate is mathematically cleaner than the old self-loop-dominated density, but it still does not give a lattice-scale scalar Einstein equation. It may remain useful as an input to a flow or a coarse-grained tensor construction.

### 13.8 The result that brings the physical statement home

The combined receipts now establish the following exact logical chain.

1. The moving involution has positive kinetic energy

\[
E_{\mathrm{flip}}=\omega_1^2+\omega_2^2.
\]

2. Complex-time evolution transports the two squared rates into exact rank-two channel data at every Hecke frequency.

3. At \(q=7\), this produces a normalized positive stress \(T_{\mathrm{ch}}\) with rank two and trace one.

4. The undeformed Brandt operator has no algebraic invariant sector or quotient of dimension eight or four over the golden field.

5. Therefore dimensional reduction cannot be a static Hecke-symmetric projection of the original operator.

6. The natural local scalar source test fails, so the continuum field equation cannot be identified with a pointwise equality on the undeformed fifteen-cell graph.

7. The exact Ward operator

\[
L(W)=D(W)-W
\]

continues to satisfy

\[
L(W)\mathbf1=0
\]

for every evolving weighted graph.

The mathematically defensible synthesis is therefore

\[
\boxed{
\begin{array}{c}
\text{energy}=\text{kinetic energy of the moving involution},\\[2pt]
\text{gravity}=\text{a flow that changes and compresses the operator geometry},\\[2pt]
\text{projection}=\text{the symmetry-broken or coarse-grained endpoint, not a static submodule},\\[2pt]
\text{Ward protection}=\bigl[D(W)-W\bigr]\mathbf1=0.
\end{array}
}
\]

This is stronger than the earlier visual analogy. The algebra itself now requires gravity to be dynamical if it is to reduce dimension.

### 13.9 The corrected research target

The target is no longer a static map satisfying

\[
UB_7=B_{E_8}U.
\]

Receipt 182 proves that this target is impossible in dimensions eight and four over \(\mathbb Q(\varphi)\).

The remaining viable target is a flow-dependent observable map

\[
\mathcal C_\tau:
\bigl(V_{15},W(\tau),T_{\mathrm{ch}}(\tau)\bigr)
\longrightarrow
\bigl(g_{\mu\nu}(\tau),T_{\mu\nu}(\tau)\bigr)
\]

with three properties:

\[
\mathcal C_\tau\bigl(L(W(\tau))\mathbf1\bigr)=0,
\]

\[
\mathcal C_{\tau_*}\bigl(\kappa_e=\Lambda\bigr)
=\operatorname{Ric}(g)-\Lambda g,
\]

and, after coarse-graining,

\[
\mathcal C_{\tau_*}\bigl(T_{\mathrm{ch}}\bigr)
=T_{\mu\nu}.
\]

The key change is that \(\mathcal C_\tau\) need not commute with the undeformed Hecke operator. The compression flow is permitted—and now required—to break the static irreducible decomposition.

A concrete next finite model is to use the channel stress as an edge source for a Ward-normalized Ricci flow,

\[
\dot w_{ij}
=w_{ij}\bigl(\kappa_i^{\mathrm{local}}-\kappa_{ij}\bigr)
+\gamma\,\mathcal S_{ij}(T_{\mathrm{ch}}),
\]

where \(\mathcal S\) must be defined locally and adjusted so every row sum is controlled. The associated kinetic operator remains \(D(W)-W\), so the photon/Goldstone zero mode is exact throughout. The test is whether the sourced flow selects a stable lower-rank geometric observable whose Gram data match the \(E_8\to H_4\) projection.

This is a proposed model, not yet a theorem. But it is now the correct model to test: the static intertwiner has been eliminated, the exact stress input has been constructed, and the Ward constraint is known.

### 13.10 Quantum-gravity status after the obstruction

This does not solve quantum gravity. It does something scientifically necessary before such a claim could be made:

- it separates the real Krein sign split from an algebraic \(E_8\) module;
- it rules out the most tempting static projection;
- it corrects an overstrong “rotation matrix carries the spectrum” reading;
- it derives an exact positive gravity-frequency channel stress;
- it shows that this stress does not satisfy the naïve local scalar field equation;
- it identifies a flow-dependent, Ward-preserving sourced geometry as the remaining route.

The result is therefore a narrowed mechanism, not a completed theory:

\[
\boxed{
\text{involution energy}
\longrightarrow
\text{transported rank-two stress}
\longrightarrow
\text{sourced Ricci compression}
\longrightarrow
\text{symmetry-broken geometric projection}
\longrightarrow
\text{continuum field equation}.
}
\]

The first arrow is exact. The stress itself is exact. The Ward protection can be exact. The final three arrows remain to be constructed and tested.

## 14. The existing phi-scaling model of gravity

Yes: the thesis already contains a concrete \(\varphi\)-scaling model of the
gravitational coupling and the Planck scale. It should not be replaced by the
projection analysis above. The two pieces answer different questions:

\[
\boxed{
\begin{aligned}
\text{golden depth} &\quad\longrightarrow\quad
    \text{the strength and scale of gravity},\\
\text{Ricci/compression flow} &\quad\longrightarrow\quad
    \text{the dynamical production of lower-dimensional geometry}.
\end{aligned}
}
\]

The exact obstruction in Section 13 does not rule out the golden-depth model.
It rules out a *static linear Hecke-equivariant subspace or quotient* of
dimension eight or four. A depth evolution is not such a static projection.
The obstruction requires any proposed reduction to explain which hypothesis it
changes: the coefficient field, linearity, equivariance, or the undeformed
operator. Evolution of the operator or observable algebra is one possibility.

### 14.1 The canonical gravity formula already in Chapter 12

Chapter 12 fixes the electron golden depth as

\[
n_e=107=Z_A n_c^2-1
\]

and places gravity at twice that depth:

\[
n_G=2n_e=214.
\]

With the exceptional prefactor, the gravitational fine-structure constant is

\[
\boxed{
\alpha_G
=\frac{Gm_e^2}{\hbar c}
=\frac{S^2}{\dim J_3(\mathbb O)}\,\varphi^{-2n_e}
=\frac{25}{27}\,\varphi^{-214}.
}
\]

Here

\[
S^2=25,
\qquad
\dim J_3(\mathbb O)=n_c^3=27.
\]

Rerunning the existing Chapter 12 receipt on 2026-09-08 gives

\[
\varphi^{-214}=1.890797356739030\times10^{-45},
\]

\[
\alpha_G^{\mathrm{framework}}
=1.750738293276880\times10^{-45},
\]

while the CODATA values used by the receipt give

\[
\alpha_G^{\mathrm{CODATA}}
=1.751809395094895\times10^{-45}.
\]

The relative offset is

\[
\frac{\alpha_G^{\mathrm{framework}}}
     {\alpha_G^{\mathrm{CODATA}}}-1
=-6.11426\times10^{-4},
\]

or \(-0.0611426\%\). This is a close numerical postdiction once the depth
\(n_e=107\) and the prefactor \(25/27\) have been selected. It is not by itself
a derivation of the continuum gravitational field equation.

**Calibration note.** Receipt 25 retains its stored inputs, including
\(m_e=9.1093837015\times10^{-31}\,\mathrm{kg}\),
\(m_ec^2=0.51099895069\,\mathrm{MeV}\), and
\(\alpha^{-1}=137.035999206\). These must not be labeled a uniform CODATA release.
The correspondence's fine-structure target remains the historical 2018 value
\(137.035999084(21)\); this gravity integration does not refit it.

### 14.2 The same formula is a Planck-scale formula

Because

\[
\alpha_G=\left(\frac{m_e}{m_{\mathrm{Pl}}}\right)^2,
\]

the coupling formula is equivalent to

\[
\boxed{
m_{\mathrm{Pl}}
=m_e\,\varphi^{107}\sqrt{\frac{27}{25}}.
}
\]

The rerun gives

\[
m_{\mathrm{Pl}}^{\mathrm{framework}}
=1.22126354310\times10^{19}\ \mathrm{GeV},
\]

against the receipt's CODATA value

\[
m_{\mathrm{Pl}}^{\mathrm{CODATA}}
=1.22089012821\times10^{19}\ \mathrm{GeV}.
\]

The relative offset is \(0.0305855\%\). The exact logarithmic position of the
CODATA Planck mass on the bare electron ladder is

\[
\log_{\varphi}\left(\frac{m_{\mathrm{Pl}}}{m_e}\right)
=107.0793303712041.
\]

The framework prefactor supplies a displacement of approximately \(0.080\) rungs

\[
\frac12\log_{\varphi}\left(\frac{27}{25}\right)
=0.079965867\ldots.
\]

Thus the integer 107 is the golden backbone and the exceptional prefactor shifts
the framework rung to \(107.079965867\ldots\). This is close to, but not identical
with, the comparison rung \(107.0793303712041\); the remaining difference is the
reported Planck-mass offset, not an exact match.

### 14.3 Why the exponent doubles

The thesis contains a two-place height

\[
\widehat h(\varphi^nP)
=h_1\varphi^{2n}+h_2\varphi^{-2n}.
\]

The ladder value is linear in the golden embedding,

\[
\frac{m(n)}{m_e}=\varphi^n,
\]

whereas the matter-place height is quadratic,

\[
h_{\mathrm{matter}}(n)=h_1\varphi^{2n}.
\]

Consequently the ratio of the electron rung to the Planck rung is

\[
\frac{h_{\mathrm{matter}}(0)}
     {h_{\mathrm{matter}}(107)}
=\frac{h_1}{h_1\varphi^{214}}
=\varphi^{-214}.
\]

The unknown absolute normalization \(h_1\) cancels exactly. Including the
exceptional finite factor gives

\[
\alpha_G
=\frac{25}{27}
 \frac{h_{\mathrm{matter}}(0)}
      {h_{\mathrm{matter}}(107)}
=\frac{25}{27}\varphi^{-214}.
\]

This is the rigorous algebraic content of the thesis statement that gravity
uses two folds where the mass ladder uses one:

\[
\boxed{
\text{mass amplitude}\sim\varphi^n,
\qquad
\text{gravitational coupling}\sim|\varphi^n|^{-2}.
}
\]

Equivalently, if the depth variable is converted to an additive scale time

\[
\tau=n\log\varphi,
\]

then the gravitational coupling is

\[
\boxed{
\gamma_G(\tau)
=\frac{25}{27}e^{-2\tau}.
}
\]

It satisfies the exact scaling law

\[
\frac{d\log\gamma_G}{d\tau}=-2,
\]

or, per discrete golden fold,

\[
\frac{\gamma_G(n+1)}{\gamma_G(n)}=\varphi^{-2}.
\]

The factor two can therefore be stated without metaphor: it is the quadratic
degree of the height or squared mass ratio. The further identification with a
gravity/gauge double copy remains a physical interpretation of that exact
quadratic identity.

### 14.4 Why the golden field does not by itself evade the obstruction

Receipt 182 factored the characteristic polynomial not only over \(\mathbb Q\)
but over

\[
K=\mathbb Q(\varphi)=\mathbb Q(\sqrt5).
\]

Over this very field, the irreducible degree pattern of the fifteen-dimensional
Brandt operator is

\[
1+1+1+12.
\]

The possible dimensions of invariant subspaces are therefore

\[
0,1,2,3,12,13,14,15.
\]

Neither eight nor four occurs. This proves an important qualification:

\[
\boxed{
\text{multiplying a fixed operator by a phi-dependent coefficient does not
create an }8\text{- or }4\text{-dimensional invariant sector}.
}
\]

A changing operator or observable algebra is one way to leave the hypotheses
of this obstruction; nonlinear coarse-graining or a different coefficient
field also changes the problem. Changing a state alone does not create a new
invariant subspace of the fixed operator. A genuine compression flow is therefore
a candidate route, not a consequence uniquely selected by the obstruction.

This distinction aligns with the thesis's own physical statement that gravity
is compression rather than an additional force living on a pre-existing
spacetime.

### 14.5 Joining the phi depth to the q=7 gravity channel

The two constructions can now be assigned non-overlapping jobs.

The golden-depth law supplies the coupling strength:

\[
\gamma_G(n)=\frac{25}{27}\varphi^{-2n},
\qquad
\gamma_G(107)=\alpha_G.
\]

The moving involution supplies positive kinetic energy:

\[
E_{\mathrm{flip}}=\omega_1^2+\omega_2^2.
\]

The \(q=7\) transport supplies a normalized positive channel stress:

\[
T_{\mathrm{ch}}^{(7)}=C_7C_7^T,
\qquad
T_{\mathrm{ch}}^{(7)}\succeq0,
\qquad
\operatorname{rank}T_{\mathrm{ch}}^{(7)}=2,
\qquad
\operatorname{Tr}T_{\mathrm{ch}}^{(7)}=1.
\]

The first sourced flow to test is therefore not one with a free coefficient
\(\gamma\). Its natural thesis normalization is

\[
\boxed{
\dot w_{ij}
=w_{ij}\bigl(\kappa_i^{\mathrm{local}}-\kappa_{ij}\bigr)
+\frac{25}{27}\varphi^{-2n(\tau)}
 \mathcal S_{ij}\!\left(T_{\mathrm{ch}}^{(7)}(\tau)\right).
}
\]

This equation is a proposed synthesis. The coefficient is inherited from the
existing gravity model; the source tensor is inherited from the exact channel
calculation; and the first term is inherited from the thesis's Ricci
compression flow. The local source map \(\mathcal S_{ij}\), the relation between
depth \(n\) and flow time \(\tau\), and the continuum coarse-graining map remain
to be derived.

The associated Ward operator remains

\[
L(W)=D(W)-W.
\]

For every weight matrix \(W(\tau)\), provided \(D\) is recomputed from the same
weights,

\[
\boxed{L(W(\tau))\mathbf1=0.}
\]

Thus the proposed sourced compression can preserve the exact constant zero
mode throughout the evolution even while the static Hecke decomposition is
broken. Its physical identification as a photon still needs a continuum map;
the identity alone proves neither unitarity nor the absence of gravitational
coupling for light.

### 14.6 The role of complex time

The thesis uses complex time for the rotating involution and channel transport.
The golden depth \(n\), however, should not automatically be identified with
ordinary physical time or with the imaginary part of complex time. At the
present level there are three parameters:

\[
z=t+i\beta
\quad\text{for phase/thermal transport},
\]

\[
n
\quad\text{for golden scale depth},
\]

and

\[
\tau
\quad\text{for Ricci/compression flow}.
\]

A completed model must give an explicit map

\[
(t,\beta,n)\longmapsto\tau
\]

or prove that one or more of these variables coincide after a constraint is
imposed. Until that map is derived, their conceptual similarity is not an
identity.

One mathematically clean option is to treat

\[
n(\tau)=\frac{\tau}{\log\varphi}
\]

as a radial or renormalization coordinate while \(z=t+i\beta\) controls the
local channel phase. Then

\[
\gamma_G(\tau)=\frac{25}{27}e^{-2\tau}
\]

weights the magnitude of the \(q=7\) source without confusing scale evolution
with Lorentzian time evolution.

### 14.7 The prefactor correction applied to the canonical thesis

Before this audit, Chapter 12 contained the older expression

\[
\frac{\alpha_G}{\alpha}\stackrel{\mathrm{older}}{=}
137\,\varphi^{-214}.
\]

This is not consistent with the chapter's prefactor-corrected equation. The
latter gives

\[
\boxed{
\frac{\alpha_G}{\alpha}
=\frac{25}{27}\,\alpha^{-1}\varphi^{-214}.
}
\]

Using the constants in receipt 25, the ratio of the older right-hand side to
the corrected one is

\[
\frac{137\varphi^{-214}}
     {(25/27)\alpha^{-1}\varphi^{-214}}
=\frac{27}{25}\frac{137}{137.035999206}
=1.079716285\ldots.
\]

The older equation is therefore \(7.97163\%\) larger. The factor \(25/27\)
cannot be retained in the Planck-scale formula and silently omitted from this
ratio. On 2026-09-08 the canonical Chapter 2, Chapter 6, Chapter 12, and Chapter
15 occurrences were corrected to the prefactor-consistent dimensionless ratio

\[
\frac{\alpha_G}{\alpha}
=\varphi^{-214}\frac{25}{27}\alpha^{-1}.
\]

The edit also removes the dimensionally misleading notation \(G/\alpha\): the
dimensionless quantity being divided by \(\alpha\) is
\(\alpha_G=Gm_e^2/(\hbar c)\), not Newton's dimensionful constant \(G\).

### 14.8 What the phi model proves, and what it does not yet prove

The current exact or directly computed statements are:

1. Given \(n_e=107\) and the prefactor \(25/27\), the coupling is exactly
   \((25/27)\varphi^{-214}\).
2. The unknown absolute height normalization cancels from the squared mass
   ratio.
3. The same equation is equivalent to the Planck-scale relation
   \(m_{\mathrm{Pl}}=m_e\varphi^{107}\sqrt{27/25}\).
4. The numerical values agree with the CODATA values used by the receipt at
   approximately \(0.061\%\) for \(\alpha_G\) and \(0.031\%\) for
   \(m_{\mathrm{Pl}}\).
5. The degree doubling \(107\mapsto214\) is exactly the squaring in the height
   or mass ratio.
6. The exact Ward zero mode survives arbitrary evolution of the weights when
   the degree matrix is updated consistently.

The model does not yet prove:

1. that the microscopic dynamics uniquely selects \(n_e=107\) without the
   framework's prior arithmetic identifications;
2. that the \(q=7\) channel stress is the physical continuum
   \(T_{\mu\nu}\);
3. that the sourced Ricci flow above is uniquely forced;
4. that its long-distance limit is the Einstein tensor equation with the
   correct tensor structure and normalization;
5. that the flow produces the required effective \(3+1\)-dimensional causal
   geometry;
6. that the quantized theory is unitary, anomaly-free, and ultraviolet
   complete.

The strongest defensible integrated statement is therefore

\[
\boxed{
\begin{array}{c}
\varphi\text{-depth fixes the proposed gravitational scale},\\[2pt]
\text{involution rates provide positive channel energy},\\[2pt]
q=7\text{ labels and transports the gravity channel},\\[2pt]
\text{Ricci flow is a candidate compression dynamics},\\[2pt]
\text{the Ward identity preserves the constant zero mode},\\[2pt]
\text{and the continuum field equation remains the bridge to derive}.
\end{array}
}
\]

So the answer is not merely that the thesis “has some phi numerology.” It has a
specific scale law with an exact squared-height identity conditional on the
mass-height identification and selected prefactor. The new algebraic obstruction
rules out the proposed static \(K\)-linear Hecke-equivariant \(15\to8\to4\)
projection. Using the scale law as the strength of dynamical compression is
one alternative to test, not a derived or unique replacement.

### 14.9 Correction and verification record

The prefactor inconsistency was fixed in the canonical source chapters on
2026-09-08. The corrected equation is now used in:

- Chapter 2, where the world-crystal coupling ratio is introduced;
- Chapter 6, where the electromagnetic shear/gravity compression comparison
  is made;
- Chapter 12, in the overview, main elastic-dual display, prefactor note, and
  summary;
- Chapter 15, where the gravitational postdiction is audited.

The correction has two parts:

\[
G/\alpha
\quad\longrightarrow\quad
\alpha_G/\alpha,
\]

because the former divides a dimensionful constant by a dimensionless one, and

\[
137\varphi^{-214}
\quad\longrightarrow\quad
\frac{25}{27}\alpha^{-1}\varphi^{-214},
\]

because the latter agrees with the chapter's defining equation
\(\alpha_G=(25/27)\varphi^{-214}\).

The following tests were then run from the edited working tree.

1. `12_cosmology_gravity/sage/25_gravity_depth_and_the_two_place_height.sage`
   passed all eight blocks. In particular, H3 verifies at 400-bit precision
   that the Chapter 12 ratio is identical to the ratio obtained from the
   defining \(\alpha_G\) equation. H8 opens canonical Chapters 2, 6, 12, and
   15 and asserts both that the retired formula is absent and that the
   corrected \(\alpha_G/\alpha\) notation is present.
2. `experiments/sage/ch12_cosmology/04_alpha_G_postdiction.sage` passed its
   independent \(<0.1\%\) postdiction threshold, returning \(0.06114\%\).
3. `11_qm_brandt_arithmetic/sage/181_gravity_q7_projection_audit.sage`
   passed 63 exact checks.
4. `11_qm_brandt_arithmetic/sage/182_e8_bridge_and_field_equation_obstruction.sage`
   passed 35 exact checks.
5. The equation-label checker found all 41 references resolved against 289
   labels. The chapter/appendix cross-reference checker resolved all 1,858
   references.
6. `git diff --check` passed after regenerating the receipt output.
7. A direct search over all canonical `NN_name/chapter.md` files found no
   remaining occurrence of either the retired
   `G/alpha = phi^{-214} * 137` wording or the displayed fraction
   \(G/\alpha\).

The repository-wide aggregate `make test` is not globally green for reasons
outside this edit. Its bibliography stage reports eight existing bibliography
problems: six article entries without a journal field and two duplicate keys.
When the remaining targets are run separately, the citation checker reports 11
missing keys in untouched chapters and the path checker reports 96 missing
receipt paths elsewhere in the corpus. Markdown lint is skipped because
`markdownlint` is not installed. These baseline failures do not alter the
passing equation, source-regression, gravity, channel, or obstruction tests
listed above, but they prevent claiming that the complete thesis test suite is
green.

### 14.10 Integration audit: thesis and correspondence

The subsequent section-by-section integration found one missed inline occurrence
of the retired formula in Chapter 2's elastic-dual summary. The earlier H8 check
matched a literal space before the multiplication command and therefore missed
the variant without that space. The earlier claim of complete source cleanup
was premature. That occurrence is now corrected, and H8 normalizes whitespace
before matching, with controls for spaced, unspaced and line-broken variants and
for the corrected formula.

Chapter 12 §12.2.1 now distinguishes the two-place height, the mass-height
identification, the involution and the physical double-copy proposal. New
§12.2.1a develops the static obstruction, channel covariance, failed scalar
source test and candidate sourced flow. Its summary and open-problem list retain
the missing dynamical and continuum steps. Correspondence §6 presents the same
argument in narrative form, with its main question updated in §11 and Q17 and
the chapter receipts linked separately from similarly numbered correspondence
notebooks.

The integration preserves the stored numerical comparisons rather than silently
mixing them into a new fit. The approximately \(0.080\)-rung prefactor shift is
not called a half rung, and it is not equated exactly with the empirical rung.
The invariant-subspace obstruction is restricted to its stated field and
equivariance hypotheses; neither a unique flow nor physical photon protection
is claimed.

Validation rerun for this integration:

- Receipt 25 completed H1–H8, including the strengthened source regression.
- Chapter 11 receipts 181 and 182 passed 63 and 35 checks respectively; their
  saved-output source hashes match the scripts.
- All local Markdown links in the letter and Chapter 12 resolve, including
  percent-encoded paths; all 144 letter reference anchors remain unique and
  their internal reference links resolve.
- The historical fine-structure target remains \(137.035999084(21)\).
- Equation references resolve: 41 references against 289 labels. All 1,857
  chapter/appendix references resolve.

These are targeted integration checks. The earlier repository-wide bibliography,
citation and receipt-path failures were not repaired or reclassified as passing.

### 14.10 Gravity does not live on the golden square-root-five plane

The phrase “phi-scaling gravity” must not be read as saying that gravitational
geometry is carried by the two-dimensional golden eigenspace. The exact
factorizations rule that out.

For \(B_2\), the golden factor over \(\mathbb Q\) is

\[
t^2+t-1,
\]

with roots

\[
\varphi-1=\frac1\varphi,
\qquad
-\varphi.
\]

For the gravity-labelled Hecke operator \(B_7\), the corresponding factor is

\[
t^2+5t+5.
\]

Over \(\mathbb Q(\varphi)\), it splits as

\[
(t-\varphi+3)(t+\varphi+2),
\]

so the two \(B_7\) eigenvalues on that plane are

\[
\varphi-3,
\qquad
-\varphi-2.
\]

This plane has dimension two over \(\mathbb Q\), or two one-dimensional lines
after adjoining \(\sqrt5\). It cannot contain an eight-dimensional bulk
carrier or a four-dimensional spacetime sector.

The complete factorization over the golden field has degree pattern

\[
1+1+1+12.
\]

The real positive Krein sector has dimension eight, but it is assembled from

\[
\boxed{
1\ \text{Eisenstein line}
+1\ \text{positive golden line}
+6\ \text{positive real directions from the wild degree-12 factor}.
}
\]

Therefore even the positive eight-dimensional sector is not a golden-field
submodule. It necessarily uses six directions belonging to the irreducible
degree-twelve arithmetic sector. This is why receipt 182 finds that the real
positive \(8\)-plane exists but is not defined over \(\mathbb Q(\varphi)\).

The corrected division of labor is

\[
\boxed{
\begin{aligned}
\mathbb Q(\sqrt5),\ \varphi^{-214}
&:\quad \text{scale and coupling hierarchy},\\
q=7,\ T_{\mathrm{ch}}^{(7)}
&:\quad \text{gravity-labelled channel and source data},\\
\text{wild degree-12 sector plus Ricci flow}
&:\quad \text{candidate carrier of geometric compression},\\
R_{\mathrm{ES}}
&:\quad \text{separate golden-coordinate map for the geometric endpoint}.
\end{aligned}
}
\]

The occurrence of golden entries in the Elser--Sloane map does not reverse this
conclusion. Receipt 182 checks that only \(\varphi-1\) is literally a \(B_2\)
eigenvalue among those entries, with \(\varphi\) matching only up to the sign
of the \(-\varphi\) eigenvalue. Coordinate entries do not construct an
intertwiner.

Thus the defensible statement is:

\[
\boxed{
\text{gravity is scaled by the golden depth, but it does not propagate solely
on the golden }\sqrt5\text{ sector}.}
\]

If dimensional compression is produced by this framework, its finite carrier
must involve the wild sector and its reduction must be dynamical or
symmetry-breaking. The golden plane provides a ruler for the strength, not the
room in which the gravitational geometry lives.

### 14.11 Ricci compression bends a Ward-protected photon

The separation in the preceding section clarifies the proposed light-bending
mechanism. The photon is not one of the golden eigenvectors. At \(q=2\), its
Brandt eigenvalue is the rational Eisenstein row-sum eigenvalue

\[
\lambda_\gamma=q+1=3,
\]

whereas the golden matter pair has eigenvalues

\[
\left\{\frac1\varphi,-\varphi\right\}.
\]

After subtracting the degree, the graph kinetic operator is

\[
L(W)=D(W)-W.
\]

For every weighted geometry \(W\), if the diagonal degree matrix is formed from
the same weights,

\[
D_{ii}(W)=\sum_jW_{ij},
\]

then

\[
\boxed{L(W)\mathbf1=0.}
\]

This is the exact Ward statement available in the finite model. The constant
mode remains massless while Ricci flow changes \(W\). Therefore compression can
alter the photon's paths and propagation rates without opening a photon mass
gap. In continuum language, gravity bends light because it changes the metric,
not because it changes a null particle into a massive one.

For a static continuum geometry written as

\[
ds^2=-N(x)^2dt^2+h_{ij}(x)dx^idx^j,
\]

a photon obeys

\[
ds^2=0.
\]

Its spatial trajectory is consequently controlled by both \(h_{ij}\) and the
spatial variation of the lapse \(N\). The Ward identity concerns the absence of
a mass term; it does not require the null trajectory to remain a straight line
in the coordinate geometry.

The strong-compression limit also needs precise language. For a stationary
observer at infinity, local frequency and coordinate frequency are related by

\[
\omega_\infty=N\,\omega_{\mathrm{local}}.
\]

As a horizon is approached,

\[
N\longrightarrow0
\quad\Longrightarrow\quad
\omega_\infty\longrightarrow0.
\]

Thus clocks and propagating signals appear to freeze relative to the exterior
time coordinate. Locally, however, the photon remains massless and moves at
\(c\); “everything stops” is the infinite-redshift statement seen from the
outside, not a local cessation of physics.

This gives the proposed framework chain:

\[
\boxed{
\begin{array}{c}
\text{increase the compression source},\\
W(\tau)\ \text{flows and the effective metric curves},\\
\text{the Ward photon remains a zero mode},\\
\text{its null paths bend with the effective metric},\\
N\to0\ \text{at a horizon gives exterior freeze-out}.
\end{array}
}
\]

Only the middle algebraic statement is presently exact in the finite graph for
arbitrary evolving weights:

\[
L(W(\tau))\mathbf1=0.
\]

The thesis identifies the normalized Ollivier--Ricci flow with gravitational
compression and already computes its finite fixed point. But the graph does not
yet supply a derived lapse functional

\[
N_i=N_i[W]
\]

or a theorem showing that some finite-flow boundary satisfies \(N_i\to0\).
Without that map, light bending and horizon freeze-out remain continuum-guided
physical identifications rather than consequences of the current graph
calculation.

The next numerical receipt should therefore track four quantities during the
sourced flow:

1. the exact smallest eigenvalue of \(L(W)\), which must remain zero;
2. the first nonzero eigenvalue and heat-kernel transport, which measure how
   accessible propagation changes;
3. an independently defined effective metric and its null paths, which test
   bending rather than photon mass generation;
4. a candidate lapse derived from the evolving local cell volume or transfer
   rate, with a registered hypothesis for the criterion \(N\to0\).

The fourth item is decisive. Increasing edge stiffness alone does not
mathematically imply that time stops: depending on the evolution convention, it
can increase rather than suppress characteristic frequencies. Freeze-out
requires a lapse or transport coefficient tending to zero. That behavior must
be derived from the compression geometry and tested, not inserted by changing
the meaning of a large coupling.

The concise corrected statement is therefore

\[
\boxed{
\text{Ricci flow curves the carrier; the rational Ward photon stays massless;
the lapse, if driven to zero, produces the observed freeze.}
}
\]

### 14.12 The photon rides the Goldstone band

The most precise lattice wording is not that the photon and the Goldstone
coordinate are automatically identical. It is that the photon propagates on,
or “rides,” the gapless channel protected by the lattice Ward identity.

Let \(u_i\) denote a lattice displacement and let \(K(W)\) be the corresponding
quadratic dynamical matrix. Translation invariance gives the acoustic sum rule

\[
\sum_jK_{ij}(W)=0,
\]

which is equivalently

\[
K(W)\mathbf1=0.
\]

For the weighted graph realization this is exactly the Laplacian identity

\[
K(W)=L(W)=D(W)-W,
\qquad
L(W)\mathbf1=0.
\]

The zero mode is the Goldstone channel. A photon wave packet can then be modeled
as an excitation whose envelope is transported in the gapless band emerging
from that channel. Near zero momentum its local dispersion has the form

\[
\omega^2(x,k)
=C^{ij}(W(x))k_i k_j+O(|k|^4),
\]

where the effective elastic or optical tensor \(C^{ij}\) is determined by the
locally deformed weights. There is no constant term:

\[
\omega^2(x,0)=0.
\]

That is the masslessness statement. Ricci compression changes \(W(x)\), hence
changes \(C^{ij}(x)\), without violating the zero-momentum Ward identity.

In the eikonal limit a ray follows the Hamilton equations of the local
dispersion:

\[
\dot x^i=\frac{\partial\omega}{\partial k_i},
\qquad
\dot k_i=-\frac{\partial\omega}{\partial x^i}.
\]

If the lattice is undeformed, \(C^{ij}\) is homogeneous and \(\dot k_i=0\), so
the ray is straight. Under inhomogeneous Ricci compression,

\[
\partial_iC^{jk}\ne0,
\]

and therefore \(\dot k_i\ne0\): the photon trajectory bends. No photon mass is
needed. The bending is a refraction or effective-metric effect caused entirely
by lattice deformation.

The strong-deformation limit can likewise be phrased as a band-transport
statement. If the deformation drives the externally measured group velocity

\[
v_g^i=\frac{\partial\omega}{\partial k_i}
\]

or the corresponding lapse factor to zero, propagation freezes relative to
the exterior clock while the band remains gapless at \(k=0\). A zero group
velocity and a zero mass gap are different properties; they can occur
simultaneously.

This produces the corrected dictionary

\[
\boxed{
\begin{aligned}
\text{Goldstone/Ward band} &:\ \text{gapless propagation channel},\\
\text{photon} &:\ \text{excitation riding that channel},\\
\text{gravity} &:\ \text{Ricci deformation of the lattice and its band metric},\\
\varphi^{-214} &:\ \text{scale of the deformation coupling},\\
\text{horizon/freeze} &:\ \text{vanishing exterior transport rate or lapse}.
\end{aligned}
}
\]

This also preserves the arithmetic separation found above. The golden
\(\sqrt5\) sector fixes the scale; the photon rides the rational Ward-protected
channel; and the larger wild-sector geometry is what the Ricci flow deforms.

### 14.13 Horizon formation is not yet lattice failure

In the lattice picture, complete mechanical failure should not be identified
with the first formation of a black hole. General relativity separates two
events:

1. a horizon or trapped surface forms when outward null propagation ceases to
   increase the exterior area;
2. a classical singularity is the later endpoint at which the continuum
   geometry becomes geodesically incomplete.

The corresponding lattice distinction is

\[
\boxed{
\begin{aligned}
\text{black-hole horizon}
&:\quad \text{outward Goldstone-band transport reaches zero},\\
\text{lattice failure}
&:\quad \text{weights, volume, rank, or local geometry become degenerate}.
\end{aligned}
}
\]

The first can occur while every local cell and bond remains regular. A photon
inside still rides the local gapless band, but every allowed outward ray is
dragged inward or held at the boundary relative to the exterior time. This is
the analogue-gravity version of a trapped surface.

Let \(v_\gamma^{\mathrm{local}}\) be the local outward group velocity of the
Goldstone band and \(v_{\mathrm{comp}}\) the inward velocity of the compressed
background. A minimal kinematic horizon criterion is

\[
\boxed{
v_{\mathrm{out}}
=N(W)\bigl(v_\gamma^{\mathrm{local}}-v_{\mathrm{comp}}\bigr)=0.
}
\]

Outside the horizon,

\[
v_\gamma^{\mathrm{local}}>v_{\mathrm{comp}},
\]

so an outward signal can escape. At the horizon the two balance. Inside,

\[
v_\gamma^{\mathrm{local}}<v_{\mathrm{comp}},
\]

so even the outward branch is carried inward. The photon can remain locally
massless throughout.

There is also a purely weighted-graph diagnostic. For a candidate interior
vertex set \(S\), define its boundary conductance

\[
\Phi_W(S)
=\frac{\displaystyle\sum_{i\in S,\,j\notin S}w_{ij}}
       {\min\{\operatorname{vol}_W(S),
              \operatorname{vol}_W(S^c)\}}.
\]

If compression makes the exterior escape time diverge, one expects

\[
\Phi_W(S)\longrightarrow0
\]

in the exterior-time description. This supplies a computable finite proxy for
a trapped region. It must be interpreted carefully: an exactly vanishing
undirected conductance literally disconnects a graph, whereas a relativistic
horizon is locally crossable inward. A causal or directed transfer operator is
therefore the more faithful final object.

Complete lattice degeneration would be a stronger condition such as

\[
\det g_{\mathrm{eff}}(W)\to0,
\qquad
\operatorname{vol}_W(S)\to0,
\qquad
\operatorname{rank}W\ \text{dropping},
\]

or bond weights reaching a surgery threshold. That is the appropriate analogue
of the singular interior, not of the horizon itself.

At that point the framework has at least three logically distinct possibilities:

1. **failure:** the finite geometry truly becomes degenerate, reproducing the
   classical singular endpoint;
2. **Ricci surgery:** the collapsing part is removed and a lower-dimensional
   core continues;
3. **bounce or saturation:** negative/stabilizing modes halt the compression at
   a finite nondegenerate core.

The existing thesis computes a normalized Ricci-flow core and proposes
stabilization by the negative sector. It therefore does not yet prove that the
lattice must fail. The finite calculation may instead favor surgery or a fixed
point. Which outcome occurs under the newly proposed \(q=7\) sourced flow is a
testable question.

The corrected physical sequence is

\[
\boxed{
\text{lattice compression}
\to\text{light bending}
\to\text{trapped-surface threshold}
\to\text{black-hole region}
\to
\begin{cases}
\text{degenerate failure},\\
\text{Ricci surgery},\\
\text{stable core or bounce}.
\end{cases}
}
\]

Thus a black hole is not “the point where the lattice has already failed.” It
is the phase in which the deformation has closed the outward propagation
channel. Lattice failure, if it occurs at all, lies deeper inside and is the
candidate microscopic replacement for the classical singularity.

### 14.14 At terminal compression, the 3+1 phase ceases to exist

If the lattice reaches a genuinely degenerate endpoint, the correct statement
is not that matter remains motionless inside an otherwise intact three-space.
The effective \(3+1\)-dimensional spacetime description itself has then left its
domain of validity.

This must again be separated from the horizon. At a regular black-hole horizon,
the four-dimensional metric is nondegenerate in a nonsingular coordinate
system. A freely falling observer crosses it without encountering a local end
of spacetime. The loss of the \(3+1\) phase belongs to a terminal interior
degeneration, if the sourced lattice flow actually reaches one.

In the lattice model, the effective inverse metric should be read from the
quadratic long-wavelength dispersion of its propagating bands. Schematically,

\[
\omega^2(x,k)
=g_{\mathrm{opt}}^{ij}(W(x))k_i k_j+O(|k|^4).
\]

After the time/lapse direction is included, an effective spacetime exists only
where the reconstructed tensor has Lorentzian rank and signature

\[
\boxed{
\operatorname{rank}g_{\mathrm{eff}}=4,
\qquad
\operatorname{sig}g_{\mathrm{eff}}=(-,+,+,+).
}
\]

The three-dimensional spatial phase separately requires

\[
\operatorname{rank}h_{\mathrm{eff}}=3,
\qquad
\det h_{\mathrm{eff}}>0.
\]

Terminal compression is then characterized by a loss of one or both
conditions, for example

\[
\det h_{\mathrm{eff}}(W)\longrightarrow0
\]

or

\[
\operatorname{rank}g_{\mathrm{eff}}(W)<4.
\]

At that point there is no longer a three-dimensional spatial volume on which
ordinary positions can be assigned, and no nondegenerate \(3+1\) causal metric
on which the photon can be described as a conventional ray. What remains is
the underlying finite operator/lattice state—the pregeometric object from
which spacetime had emerged—not a smaller object located inside classical
space.

The full phase sequence is therefore

\[
\boxed{
\begin{array}{rcl}
\text{weak deformation}
&:& \text{regular }3+1\text{ geometry; null rays bend},\\
\text{horizon threshold}
&:& \text{outward transport closes; }3+1\text{ remains locally regular},\\
\text{interior compression}
&:& \text{all future propagation is directed inward},\\
\text{terminal rank loss}
&:& \text{the effective }3+1\text{ phase no longer exists}.
\end{array}
}
\]

This gives a sharper meaning to “everything stops.” At the horizon, processes
freeze only relative to an exterior time coordinate. At terminal rank loss,
ordinary spatial distance and causal time are no longer defined by the
effective theory at all.

The current thesis does not yet compute

\[
g_{\mathrm{eff}}[W]
\]

along the sourced \(q=7\) Ricci flow, so terminal loss of signature or rank is a
registered hypothesis, not a derived result. Receipt 183 should make this the
decisive observable: reconstruct the low-momentum band metric at every flow
step and determine whether it remains Lorentzian, reaches a finite fixed point,
undergoes surgery, or loses rank.

## 15. The tetrahedron rides the jitterbug: an exact local compression law

The phrase “tetrahedron jitterbug” has a precise version, but it requires one
geometric distinction. The full Fuller family

\[
v(t)=\{(\pm1,\pm t,0)\ \text{and cyclic permutations}\}
\]

is the twelve-labelled-vertex spacetime cell. At \(t=1\) it is a
cuboctahedron; at \(t=0\), pairs coincide and its support is an octahedron. A
four-vertex regular tetrahedron is therefore not a complete stage of this
family. This was already established by the canonical Chapter 4 geometry
audit.

That fact does not prevent a matter tetrahedron from being embedded in and
transported by the jitterbug. The exact construction below shows that this is
what happens. It supplies a clean local kinematic map between the cell’s
one-dimensional compression coordinate and one tetrahedral matter unit.

The full calculation is in receipt
`04_substrate/sage/184_tetrahedron_rides_jitterbug_compression.sage`, with
machine-readable output in
`04_substrate/sage/_out/184_tetrahedron_rides_jitterbug_compression.json`.
All 54 checks pass exactly.

### 15.1 Selecting the embedded matter tetrahedron

Choose the centre

\[
o=(0,0,0)
\]

and the following three continuously labelled vertices of \(v(t)\):

\[
r_1(t)=(1,t,0),\qquad
r_2(t)=(t,0,1),\qquad
r_3(t)=(0,1,t).
\]

Each \(r_a(t)\) belongs to the full twelve-point jitterbug for every \(t\).
The four-point set

\[
T(t)=\{o,r_1(t),r_2(t),r_3(t)\}
\]

is the embedded matter unit. It is not being asserted that \(T(t)\) is the
whole spacetime cell. Rather, \(T(t)\) is a distinguished subconfiguration
inside the moving cell.

At \(t=1\),

\[
r_1=(1,1,0),\qquad
r_2=(1,0,1),\qquad
r_3=(0,1,1).
\]

These are norm-two roots satisfying

\[
r_a\cdot r_a=2,
\qquad
r_a\cdot r_b=1\quad(a\ne b).
\]

Consequently the origin together with the three roots is exactly the thesis’s
\(E_8\) \(A_2\)-plaquette matter tetrahedron: every pair of its four points is
separated by squared distance \(2\).

The chosen face is not exceptional. Exact enumeration finds all eight
nearest-neighbour triangular faces of the $t=1$ cuboctahedron. Adjoining the
origin to each face produces eight embedded matter tetrahedra, and all eight
obey the same edge identities, the same first-order tangent, and the same
volume formula below.

This establishes the rigorous version of the geometric language:

\[
\boxed{
\text{the twelve-point spacetime cell jitterbugs, while an embedded
four-point matter tetrahedron rides that motion.}
}
\]

### 15.2 The six edge lengths along the motion

There are two symmetry classes among the six tetrahedral edges. The three
centre-to-vertex edges have squared length

\[
R^2(t)=\lVert r_a(t)-o\rVert^2=1+t^2.
\]

The three edges of the outer triangular face have squared length

\[
F^2(t)
=\lVert r_a(t)-r_b(t)\rVert^2
=2(t^2-t+1),
\qquad a\ne b.
\]

Their exact difference is

\[
\boxed{
F^2(t)-R^2(t)=(t-1)^2.
}
\]

This identity is the key result. At the cuboctahedral saddle \(t=1\),

\[
R^2(1)=F^2(1)=2.
\]

Their first derivatives also agree:

\[
\left.\frac{dR^2}{dt}\right|_{t=1}
=\left.\frac{dF^2}{dt}\right|_{t=1}
=2.
\]

Moreover,

\[
\left.(F^2-R^2)\right|_{t=1}=0,
\qquad
\left.\frac{d}{dt}(F^2-R^2)\right|_{t=1}=0,
\]

whereas

\[
\left.\frac{d^2}{dt^2}(F^2-R^2)\right|_{t=1}=2.
\]

Therefore a small contraction \(t=1-\epsilon\) gives

\[
R^2=2-2\epsilon+\epsilon^2,
\qquad
F^2=2-2\epsilon+2\epsilon^2.
\]

All six edges shrink by the same amount at linear order. The departure from a
regular tetrahedron is only

\[
F^2-R^2=\epsilon^2.
\]

Thus the matter unit is protected against first-order shape distortion by the
geometry of the jitterbug itself. It compresses isotropically to first order,
and only develops a trigonal distortion at second order. This gives a concrete
local version of “Goldstone protection under compression”: the first-order
collective motion changes scale without splitting the six matter-edge lengths.
That interpretation is geometric; the edge identities themselves are exact.

### 15.3 The tetrahedral volume and what \(t\) cannot do

The coordinate matrix of the three outer vertices has determinant

\[
\det[r_1\ r_2\ r_3]=-(1+t^3).
\]

For \(0\le t\le1\), the tetrahedral volume is therefore

\[
\boxed{
V_T(t)=\frac{1+t^3}{6}.
}
\]

At the flat saddle,

\[
V_T(1)=\frac13,
\]

which is the volume of a regular tetrahedron of side \(\sqrt2\). Its initial
volume derivative is

\[
V_T'(1)=\frac12.
\]

An inward displacement \(dt<0\) therefore reduces the volume.

However,

\[
V_T(0)=\frac16>0.
\]

In fact,

\[
V_T(t)\ge\frac16
\qquad(0\le t\le1).
\]

This is an equally important exact result. The displayed jitterbug coordinate
describes the onset and finite octahedral phase of compression, but it cannot
by itself make this embedded tetrahedron singular. A terminal volume collapse
cannot be obtained merely by sending \(t:1\to0\). It requires the thesis’s
post-octahedral continuation, a separate BKL scale variable, or a Ricci-surgery
rule.

Therefore the correct sequence is

\[
\boxed{
\text{regular matter tetrahedron at }t=1
\to
\text{first-order isotropic compression}
\to
\text{second-order distortion}
\to
\text{finite tetrahedral volume at }t=0.
}
\]

The final singular or lower-dimensional transition is not contained in \(t\)
alone.

### 15.4 Exact golden involution energy

Now consider the two-dimensional dark subspace of \(B_2(167)\), with

\[
d_1=e_4-e_6,
\qquad
d_2=e_7-e_8.
\]

In this basis the restricted Brandt operator is

\[
B_2|_{\mathcal D}
=
\begin{pmatrix}
0&-1\\
-1&-1
\end{pmatrix},
\]

whose characteristic polynomial is

\[
x^2+x-1.
\]

Its two eigenvalues are

\[
\lambda_+=\frac{\sqrt5-1}{2}=\frac1\varphi,
\qquad
\lambda_-=-\frac{\sqrt5+1}{2}=-\varphi.
\]

For either eigenvalue define

\[
\psi_\lambda=d_1-\lambda d_2.
\]

Then

\[
B_2\psi_\lambda=\lambda\psi_\lambda.
\]

Let \(P_{\rm out}\) project away from the four coordinates supporting
\(d_1,d_2\). The exact linear trapping identity is

\[
\boxed{
P_{\rm out}B_2\psi_\lambda=0.
}
\]

Thus the golden excitation has no linear amplitude in the bright output
channels.

The sign-even density is the componentwise square

\[
\rho_\lambda=\psi_\lambda\odot\psi_\lambda.
\]

For

\[
u=e_3+e_5,
\qquad
v=e_{13},
\]

the exact nonlinear exit is

\[
\boxed{
P_{\rm out}B_2\rho_\lambda
=2\left(u+\lambda^2v\right).
}
\]

This is the finite Brandt-space analogue of the high-frequency mechanism in
the Navier–Stokes comparison: the flip-odd carrier can have zero linear exit,
while its flip-even quadratic load survives.

The coefficient of \(u\) is \(2\); the coefficient of \(v\) is
\(2\lambda^2\). Under the thesis’s channel identification \(u=\) shear/EM and
\(v=\) compression/gravity, the raw compression-to-shear ratios are

\[
\frac{C_+}{S_+}=\lambda_+^2=\frac1{\varphi^2}<1,
\]

and

\[
\boxed{
\frac{C_-}{S_-}=\lambda_-^2=\varphi^2>1.
}
\]

The negative golden conjugate is therefore the compression-dominant branch.
This statement does not mean that gravity propagates as the golden mode. The
mode remains linearly dark. Its even energy density loads a separate bright
compression channel.

### 15.5 The exact edge load selects the Ricci-shrinking seam

Using the reversible Brandt metric \(G\), the normalized Dirichlet load of a
mode on an edge \(e=(i,j)\) is

\[
q_e(\psi)
=\frac{G_{ii}B_{ij}(\psi_i-\psi_j)^2}
       {\langle\psi,\psi\rangle_G}.
\]

Every \(q_e\) is nonnegative, and the sum over supported edges is

\[
\sum_e q_e(\psi_\lambda)
=3-\lambda>0.
\]

For the compression-dominant mode \(\lambda_-=-\varphi\), the edge
\((7,8)\) is strictly the most heavily loaded edge. Its exact load is

\[
\boxed{
q_{78}(\psi_-)=1+\frac{\sqrt5}{5}.
}
\]

After subtracting the fixed-total-weight mean, the predicted logarithmic
edge tangent is

\[
\boxed{
\left.\frac{d\log w_{78}}{d\tau}\right|_{\rm load}
=-\frac{33}{40}-\frac{7\sqrt5}{40}<0.
}
\]

Independently, the exact initial Ollivier curvature calculation gives

\[
\bar\kappa=-\frac3{20},
\qquad
\kappa_{78}=\frac13.
\]

Therefore normalized Ricci flow gives

\[
\boxed{
\left.\frac{d\log w_{78}}{d\tau}\right|_{\rm Ricci}
=\bar\kappa-\kappa_{78}
=-\frac{29}{60}<0.
}
\]

The quadratic golden load and the Ricci curvature field therefore select the
same seam for contraction. This is stronger than a qualitative analogy:

\[
\boxed{
\text{the linearly trapped negative-golden excitation puts its largest
positive energy load on the edge that exact Ricci flow shrinks.}
}
\]

What is not yet derived is a full edge-to-edge mobility turning every
\(q_e\) into the entire Ricci tangent. The identity mobility has a large global
residual. The exact seam agreement supplies a local constitutive anchor, not a
global equality of fields.

### 15.6 Closing the force-to-motion chain with one stated constitutive law

The jitterbug receipt shows that \(t\) is one-dimensional. Its contraction and
expansion endpoints are opposite directions on the same tangent line, not two
independent linear coordinates. That removes an ambiguity: a scalar
compression pressure can couple directly to the scalar tetrahedral volume.

Introduce a positive coupling \(g>0\) and define the pressure carried by the
quadratic compression output as

\[
p_\psi=2g\lambda^2.
\]

Take the interaction free energy to be the ordinary pressure-volume term

\[
\mathcal F_{\rm int}(t)
=p_\psi V_T(t)
=2g\lambda^2\frac{1+t^3}{6}.
\]

Finally let \(M(t)>0\) be the scalar jitterbug mobility and use gradient flow:

\[
\dot t=-M(t)\frac{d\mathcal F_{\rm int}}{dt}.
\]

Because

\[
\frac{dV_T}{dt}=\frac{t^2}{2},
\]

the resulting equation is

\[
\boxed{
\dot t=-M(t)g\lambda^2t^2.
}
\]

At the flat saddle \(t=1\),

\[
\boxed{
\dot t(0)=-M(1)g\lambda^2<0.
}
\]

Thus positive quadratic involution energy points unambiguously toward the
contracting jitterbug branch. For the two golden modes,

\[
\dot t_+=-M(1)g\varphi^{-2},
\qquad
\dot t_-=-M(1)g\varphi^2.
\]

Their exact initial speed ratio is

\[
\boxed{
\frac{|\dot t_-|}{|\dot t_+|}
=\varphi^4
=\frac{7+3\sqrt5}{2}
\approx6.854101966.
}
\]

This is the rigorous conditional form of the proposed statement “gravity is
compression and energy is involution”:

\[
\boxed{
\begin{gathered}
\text{golden involution eigenmode is linearly trapped},\\
\text{its even square has a positive compression coefficient},\\
\text{positive pressure-volume coupling gives }\dot t<0,\\
\text{and the embedded matter tetrahedron shrinks isotropically to first order}.
\end{gathered}
}
\]

The algebra and geometry are exact. The choice
\(\mathcal F_{\rm int}=p_\psi V_T\) and the mobility \(M\) are the explicitly
registered constitutive assumptions. They are no longer hidden inside a
metaphor or an arbitrary edge kernel.

### 15.7 Relation to the \(q=7\), Ricci, and Ward calculations

Receipt 183 tests a different but complementary source: the exact rank-two
\(q=7\) channel stress is lifted from vertices to \(B_2\) edges and inserted
into a positive normalized Ricci flow. Its current dense scan has 16 passing
checks.

### 15.10 Exact parity bridge to Turok’s two sheets and black mirrors

The tetrahedron-to-sheet coordinate has a natural continuation through the
rank-two locus. Allow

\[
-1\le s\le1.
\]

The moving fourth point remains

\[
o_s=(1-s)c.
\]

The plane reflection in \(x+y+z=2\) fixes the three face vertices and sends

\[
\boxed{
s\longmapsto-s.
}
\]

At \(s=1\), the fourth point is the origin. At \(s=-1\), it is

\[
o_{-1}=2c
=\left(\frac43,\frac43,\frac43\right),
\]

which is exactly the reflection of the origin through the triangular face.
Thus the two sides are not two unrelated tetrahedra. They are an exact pair
of mirror tetrahedral packings sharing the sheet at \(s=0\).

The parity of their geometric data is:

\[
\boxed{
\begin{array}{c|c}
\text{odd under }s\mapsto-s
&\text{even under }s\mapsto-s\\
\hline
\text{signed normal height }-2s
&\text{all squared edge lengths}\\
\text{oriented six-volume }-2s
&\text{Gram metric}\\
\text{orientation}
&\ell_c^2(s)=\frac23+\frac43s^2
\end{array}
}
\]

Both odd quantities have a simple zero at the sheet. The rank is

\[
3\longrightarrow2\longrightarrow3
\]

as \(s\) passes from positive values through zero to negative values.

This is the same local parity pattern used by the Tzanavaris–Boyle–Turok
black mirror. Their transverse coordinate \(\sigma\) changes sign between two
mirror exterior sheets. Near the gluing surface, their radius is even:

\[
r(\sigma)=r_+ + \alpha^2\sigma^2,
\]

while the appropriate lapse/coframe direction is odd and has a simple zero.
The tetrahedral packing has the exact finite analogue

\[
\boxed{
\sigma\leftrightarrow s,
\qquad
r-r_+\leftrightarrow
\ell_c^2(s)-\ell_c^2(0)=\frac43s^2,
\qquad
e^\perp\leftrightarrow-2s.
}
\]

This comparison is equation-level: the transverse coordinate is odd, the
radius-like variable is quadratic and even, the coframe determinant changes
orientation through a simple zero, and the metric data are preserved by the
reflection.

It also sharpens the physical quark picture. The two local histories are

\[
\begin{array}{ccc}
\text{quark tetrahedron} &\longrightarrow& \text{sheet}\\
s>0 && s=0\\[3pt]
\text{CPT-reflected tetrahedron} &\longrightarrow& \text{same sheet}\\
s<0 &&
\end{array}
\]

or, in the folded black-mirror reading,

\[
\boxed{
\text{quark on one exterior sheet}
+\text{ CPT image on the other}
\longrightarrow
\text{meeting/annihilation at the rank-two horizon packing}.
}
\]

This is closely aligned with Turok’s proposed collapse picture, where an
infalling particle and its CPT continuation meet at the apparent-horizon
mirror rather than passing into a conventional black-hole interior.

#### 15.10.1 The angular antipode

Turok’s black-mirror CPT map is not merely
\(\sigma\mapsto-\sigma\). It combines the sheet exchange with the antipodal
map on the angular two-sphere. The finite cuboctahedral geometry supplies a
candidate discrete counterpart.

The cuboctahedron has eight triangular faces. Exact enumeration shows that
they form four antipodal pairs. Vertex antiposition

\[
x\longmapsto-x
\]

is fixed-point-free on its twelve vertices and maps every triangular face
\(F\) to a distinct opposite face \(-F\). Therefore the combined map

\[
\boxed{
\Theta_{\rm geom}:(s,F)\longmapsto(-s,-F)
}
\]

satisfies

\[
\Theta_{\rm geom}^2=1
\]

and has no fixed triangular face state even at \(s=0\). This is the finite
polyhedral analogue of

\[
(\sigma,\Omega)\longmapsto(-\sigma,-\Omega)
\]

on the black mirror.

This geometrical involution should not yet be identified with the Brandt
Atkin–Lehner involution \(U\). The finite operator has a precisely known
\(13+2\) sheet-parity split and makes the golden sector odd, whereas
\(\Theta_{\rm geom}\) currently acts on face labels and the flattening
coordinate. The missing intertwiner is a map

\[
\mathcal I:
\{\text{face/packing states}\}
\longrightarrow
\{\text{Brandt states}\}
\]

satisfying

\[
\mathcal I\Theta_{\rm geom}=U\mathcal I.
\]

That equation is now the precise algebraic sheet-matching target.

#### 15.10.2 What this may explain in the black-mirror construction

The Turok black mirror replaces a conventional interior with a second exterior
sheet. The two exteriors meet at the horizon; the metric and curvature
invariants remain finite, but selected metric eigenvalues or coframe
components have simple zeros and exchange across the mirror. The tetrahedral
model gives a microscopic packing interpretation of that mild degeneracy:

\[
\boxed{
\text{the vanishing coframe direction is the normal height of the quark
tetrahedron as it flattens into the shared sheet.}
}
\]

No infinite curvature is required for the local packing rank to fall. The
metric tangential to the sheet stays finite, while one normal direction is
lost at the transition. Continuing through the zero restores a rank-three
packing with opposite orientation rather than entering a lower-radius
interior. This is precisely the topology suggested by two exteriors glued at
a mirror.

The black-mirror two-sided action vanishes because contributions from the two
oppositely oriented sides cancel. The tetrahedral construction has an odd
oriented volume and even local metric/energy data. That parity is compatible
with such a cancellation:

\[
\mathcal V(-s)=-\mathcal V(s),
\qquad
\mathcal E(-s)=\mathcal E(s).
\]

However, compatibility is not a derivation of the gravitational action. The
discrete boundary term, its orientation convention, and the continuum limit
must still be supplied.

#### 15.10.3 The extremal caveat is essential

The stationary charged rotating black-mirror construction reviewed for the
Turok letter assumes a sub-extremal Kerr–Newman black hole with distinct real
horizon roots. Its usual near-horizon coordinate depends on
\(\Delta_r'(r_+)\). At extremality,

\[
\Delta_r'(r_+)=0,
\]

so the non-extremal near-tip parametrization degenerates. The black-mirror
paper does not establish the exact extremal limit; this is already one of the
questions registered in the letter.

The tetrahedral sheet construction therefore does not merely reproduce an
already solved result from Turok. It offers a candidate microscopic answer to
his open extremal question:

\[
\boxed{
\text{at Kerr--Newman extremality, the local quark packing can lose its
normal direction and glue directly to its reflected packing across a
rank-two sheet.}
}
\]

To establish that answer, four bridges remain:

1. derive the sheet coefficient
   \(\delta_{\rm KN}\) from the microscopic tetrahedral Hessian;
2. construct the Lorentzian lapse and show that the rank-two packing surface
   is null;
3. prove the intertwining relation between geometric sheet reflection,
   angular antiposition, and the Brandt involution \(U\);
4. glue the eight local triangular patches into the correct global horizon
   topology and derive the boundary/action cancellation.

Receipt 186 verifies the reflection, odd/even parity, simple coframe zero,
quadratic radius-like variable, rank transition, four antipodal face pairs,
and fixed-point-free combined sheet map in 18 exact checks. These are exact
finite-geometric facts. Their identification with the physical black mirror
remains a sharply formulated continuum problem.

For every recorded flow step, the degree-tracking Laplacian obeys

\[
L(W)\mathbf1=0
\]

to numerical residual below \(10^{-12}\). The Ward/Goldstone zero mode is
therefore preserved even while the edge geometry changes.

At the physical strength

\[
\alpha_G=\frac{25}{27}\varphi^{-214}
=1.7507382932768796\times10^{-45},
\]

the source-to-Ricci initial tangent-norm ratio is

\[
4.8012488182939654\times10^{-45}.
\]

The physical-source run is bitwise identical to the unsourced run in this
order-one, double-precision, dimensionless normalization. This does not say
that physical gravity vanishes. It says that the conversion from the physical
coupling to the dimensionless Ricci time and stiffness has not yet been
derived; inserting \(\alpha_G\) directly into an order-one normalized flow
cannot resolve the effect.

The rescaled scan uses

\[
\lambda\in
\{0,\alpha_G,0.1,0.25,0.5,0.75,1,1.5,2,3,4\}.
\]

The first scanned value for which the final reversible Cheeger proxy falls
below \(10^{-8}\) is

\[
\lambda=1,
\qquad
\Phi_W\approx3.7979\times10^{-10}.
\]

At \(\lambda=4\),

\[
\Phi_W\approx1.8240\times10^{-50}.
\]

At the relative edge threshold \(10^{-8}\), the active support then has
component sizes

\[
\((2,1,1,1,1,1,1,1,1,1,1,1,1,1)\).
\]

This is effective fragmentation at the selected numerical threshold, not an
exact finite-time graph disconnection. The exponential update leaves every
initially positive edge strictly positive after every finite step. It follows
that an exact horizon surgery or topology change requires either an asymptotic
limit or a separate causal/surgery rule.

The computed heat spectral-dimension peak changes from approximately

\[
d_{s,\max}=1.71147
\]

in the unsourced final state to

\[
d_{s,\max}=1.08907
\]

at the strong final state. This is evidence of spectral freeze-out in the
finite graph. It is not evidence that spacetime has become “one-dimensional,”
because no momentum-coordinate embedding or Lorentzian band metric was used
in that rank count.

Receipt 183 and receipt 184 therefore answer different links:

\[
\begin{array}{c|c}
\text{receipt 183} &
q=7\text{ sourced finite Ricci evolution, Ward preservation, cut proxy}\\
\hline
\text{receipt 184} &
\text{exact golden load, seam contraction, tetrahedral jitterbug mobility}
\end{array}
\]

The former tests global nonlinear flow after an explicit edge-lift model. The
latter removes arbitrariness from the local geometric coordinate by using the
actual jitterbug volume. A future combined receipt should drive \(t(x,\tau)\)
with the exact Dirichlet load, then derive its continuum elastic operator and
calibrate the physical factor \(\alpha_G\).

### 15.8 What has now been solved, and what has not

The following chain is now exact or exact conditional on a single displayed
constitutive law:

1. \(B_2\) has a two-dimensional golden dark sector with eigenvalues
   \(1/\varphi\) and \(-\varphi\).
2. Each golden mode has zero linear exit.
3. Its componentwise square has the exact positive exit
   \(2(u+\lambda^2v)\).
4. The negative conjugate is compression-dominant by the factor
   \(\lambda_-^2=\varphi^2\).
5. Its Dirichlet energy is positive and is maximally concentrated on the
   \((7,8)\) seam.
6. Its normalized load shrinks that seam.
7. Exact normalized Ollivier-Ricci flow independently shrinks the same seam.
8. A four-point \(E_8\) matter tetrahedron is embedded in the twelve-point
   jitterbug at \(t=1\).
9. All six tetrahedral edges shrink equally at first order under \(t<1\).
10. With the explicitly stated pressure-volume coupling, the quadratic
    compression energy produces \(\dot t<0\).
11. The Ward zero mode survives the tested sourced Ricci flows.

The following claims remain open:

1. deriving the coefficient \(g\) and mobility \(M\) from the Brandt algebra,
   rather than treating them as constitutive material data;
2. deriving a field \(t(x,\tau)\) and its spatial stiffness or Green function;
3. deriving the continuum elastic tensor and showing that its long-wave
   equation is Einstein’s field equation rather than merely a compression
   equation;
4. constructing the causal/directed propagation operator whose vanishing
   outward characteristic defines a horizon;
5. continuing beyond the finite \(t=0\) octahedral endpoint to a proved
   surgery, bounce, or rank-loss phase;
6. reconstructing a Lorentzian \(3+1\) band metric and demonstrating its
   controlled ultraviolet reduction from the proposed \(8\to4\to\cdots\)
   projection;
7. proving renormalization, unitarity, and agreement with the tested classical
   and quantum regimes of gravity.

Accordingly, this is not yet a solution of quantum gravity. It is a
substantial local closure of the proposed microscopic mechanism: the source,
its parity, its compression bias, its maximally loaded seam, the cell’s
allowed scalar deformation, and the first-order response of the embedded
matter tetrahedron are now all explicit and exactly testable.

The next decisive mathematical object is no longer an unspecified “mobility.”
It is the spatially coupled jitterbug field

\[
t=t(x,\tau)
\]

with an action of the form

\[
\mathcal S_t
=\int d\tau\,d^3x
\left[
\frac{\rho_t}{2}(\partial_\tau t)^2
-\frac{K_t}{2}|\nabla t|^2
-U_0(t)
-2g\lambda^2V_T(t)
\right],
\]

or its discrete cell-lattice version. The coefficients \(\rho_t,K_t,g\), the
causal complex-time continuation, and the relationship between the resulting
acoustic metric and \(g_{\mu\nu}\) must be derived rather than fitted. That is
the shortest remaining route from the exact finite arithmetic result to an
actual gravitational field theory.

### 15.9 The quark packing breaks into a sheet at the Kerr–Newman limit

The statement “one tetrahedron is a quark, and past its limit the packing
breaks into a sheet” requires a second coordinate in addition to the
jitterbug compression \(t\). Receipt 184 proves that \(t:1\to0\) leaves the
embedded tetrahedron with finite volume \(1/6\). Therefore its actual breaking
cannot be identified with the ordinary octahedral endpoint.

Introduce a flattening coordinate \(s\). Keep the outer face

\[
r_1=(1,1,0),\qquad
r_2=(1,0,1),\qquad
r_3=(0,1,1),
\]

whose plane is

\[
x+y+z=2.
\]

Its centroid is

\[
c=\frac13(r_1+r_2+r_3)
=\left(\frac23,\frac23,\frac23\right).
\]

Move the fourth tetrahedral point according to

\[
o_s=(1-s)c.
\]

At \(s=1\),

\[
o_1=0,
\]

and the four points form the regular \(E_8\) matter tetrahedron of squared
edge length \(2\). This is the quark packing.

At \(s=0\),

\[
o_0=c,
\]

so the fourth point lies in the triangular face plane. The exact determinant
is

\[
\boxed{
\det[r_1-o_s,\ r_2-o_s,\ r_3-o_s]=-2s.
}
\]

Consequently

\[
\boxed{
V_{\rm flat}(s)=\frac{s}{3}.
}
\]

The relative-coordinate rank changes as

\[
\operatorname{rank}R(s=1)=3,
\qquad
\operatorname{rank}R(s=0)=2.
\]

The three outer edges remain fixed at squared length \(2\). The three edges
from the moving central point to the outer vertices remain mutually equal and
have

\[
\ell_c^2(s)=\frac{2+4s^2}{3}.
\]

Thus

\[
\ell_c^2(1)=2
\]

in the regular tetrahedral quark, while

\[
\ell_c^2(0)=\frac23
\]

when the fourth site reaches the face centroid. At that endpoint the packing
has exactly zero three-volume and only a two-dimensional triangular support.
This is a literal sheet transition, not a metaphorical decrease in volume.

The corrected local geometry is therefore

\[
\boxed{
\begin{array}{ccl}
t &:& \text{collective spacetime-cell compression coordinate},\\
s &:& \text{tetrahedral packing rank/flattening coordinate},\\
t=1,\ s=1 &:& \text{regular tetrahedral quark at the flat saddle},\\
t<1,\ s=1 &:& \text{compressed but unbroken quark},\\
s=0 &:& \text{broken rank-two sheet}.
\end{array}
}
\]

#### 15.9.1 The Kerr–Newman boundary

For a four-dimensional asymptotically flat Kerr–Newman solution in
geometrized units, define

\[
a=\frac JM.
\]

The radial horizon polynomial is

\[
\Delta_{\rm KN}(r)
=r^2-2Mr+a^2+Q^2
=(r-M)^2-\Xi,
\]

where

\[
\boxed{
\Xi=M^2-a^2-Q^2.
}
\]

Equivalently, the dimensionless discriminant is

\[
\boxed{
\delta_{\rm KN}
=\frac{\Xi}{M^2}
=1-\frac{J^2}{M^4}-\frac{Q^2}{M^2}.
}
\]

The horizon radii are

\[
r_\pm=M\pm\sqrt{\Xi}.
\]

Therefore:

\[
\begin{array}{c|c}
\Xi>0 & \text{two real horizon roots}\\
\Xi=0 & \text{one extremal double horizon at }r=M\\
\Xi<0 & \text{no real Kerr--Newman horizon}
\end{array}
\]

The extremal surface

\[
\boxed{
M^2=a^2+Q^2
}
\]

is the only sharp classical Kerr–Newman limit available for the proposed
packing transition.

#### 15.9.2 A first-order packing law

If the tetrahedron merely became soft at extremality and flattened only later,
a quadratic Landau coefficient proportional to \(\delta_{\rm KN}\) would
suffice. The stronger statement here is that the packing changes from
tetrahedron to sheet at the limit itself. That is naturally a first-order
transition between two locally stable packings.

Let \(s=1\) denote the tetrahedral minimum and \(s=0\) the sheet minimum. A
minimal two-well free energy is

\[
\boxed{
\mathcal F_{\rm pack}(s;\delta_{\rm KN})
=A s^2(1-s)^2
-\kappa\delta_{\rm KN}(3s^2-2s^3),
}
\]

with \(A,\kappa>0\). Both endpoints are stationary:

\[
\partial_s\mathcal F_{\rm pack}(0;\delta)=0,
\qquad
\partial_s\mathcal F_{\rm pack}(1;\delta)=0.
\]

Their exact energy difference is

\[
\boxed{
\mathcal F_{\rm tetra}-\mathcal F_{\rm sheet}
=-\kappa\delta_{\rm KN}.
}
\]

Hence

\[
\begin{array}{c|c}
\delta_{\rm KN}>0
&\mathcal F_{\rm tetra}<\mathcal F_{\rm sheet}:
\text{ the tetrahedral quark packing is preferred},\\
\delta_{\rm KN}=0
&\mathcal F_{\rm tetra}=\mathcal F_{\rm sheet}:
\text{ the two packings coexist at extremality},\\
\delta_{\rm KN}<0
&\mathcal F_{\rm sheet}<\mathcal F_{\rm tetra}:
\text{ the rank-two sheet is preferred}.
\end{array}
\]

At extremality, the barrier at \(s=1/2\) is

\[
\mathcal F_{\rm pack}\left(\frac12;0\right)=\frac A{16}.
\]

The order parameter can therefore jump discontinuously from \(s=1\) to
\(s=0\) by nucleation or tunnelling when the endpoint energies cross. In this
precise model, “the packing breaks at the Kerr–Newman limit” means

\[
\boxed{
\delta_{\rm KN}\downarrow0:
\qquad
\text{tetrahedral quark}
\longrightarrow
\text{rank-two sheet}.
}
\]

The golden involution still supplies the compressive drive. For the negative
golden mode, the \(t\)-direction curvature of the pressure-volume term at the
flat saddle remains

\[
\left.\frac{\partial^2\mathcal F_{\rm comp}}{\partial t^2}\right|_{t=1}
=2g\varphi^2>0.
\]

Thus the collective compression coordinate need not fail when the packing
breaks. Instead, an independent tetrahedral degree of freedom changes rank:

\[
\boxed{
\text{golden involution energy compresses }t;
\quad
\delta_{\rm KN}=0\text{ exchanges the stable packing from }s=1\text{ to }s=0.
}
\]

#### 15.9.3 The physical boundary of the claim

Three distinctions must be preserved.

First, \(\Xi=0\) is a genuine Kerr–Newman black hole with a degenerate
horizon. But \(\Xi<0\) is not a more strongly compressed Kerr–Newman black
hole; the classical horizon roots are complex. If the physical system crosses
the bound while remaining a black hole, it must shed angular momentum or
charge, increase its mass, undergo surgery, or enter dynamics outside the
classical Kerr–Newman family.

Second, the rank-two triangular packing is a local sheet. The global horizon
of an asymptotically flat Kerr–Newman black hole has spherical topology. A
small patch of that horizon can be represented by a sheet-like local lattice,
but identifying the complete sheet complex with the global horizon requires
the gluing map and its topology. Neither the four-point flattening calculation
nor the Brandt graph supplies that gluing yet.

Third, the equality between the microscopic packing discriminant and
\(\delta_{\rm KN}\) is a constitutive identification:

\[
\lambda_{\min}
\left(
\frac{\partial^2\mathcal F_{\rm lattice}}
     {\partial\eta^2}
\right)
\stackrel{?}{=}
\kappa\delta_{\rm KN}.
\]

The left side must ultimately be computed from the sourced lattice Hessian;
the right side is fixed by classical general relativity. Receipt 185 proves
the consequences of equating them and provides an exact falsifiable target.
It does not yet derive the equality.

The result is therefore a rigorous phase model rather than a completed
microscopic black-hole derivation:

\[
\boxed{
\text{quark}
=\text{stable tetrahedral packing};
\quad
\text{extremal Kerr--Newman limit}
=\text{packing coexistence};
\quad
\text{break}
=\text{rank }3\to2\text{ sheet transition}.
}
\]

Receipt 185 verifies the Kerr–Newman discriminant, the tetrahedron-to-sheet
rank change, the continuous soft-mode alternative, the first-order two-well
transition, and the nonvanishing golden compression stiffness in 33 exact
checks.

### 15.11 The sheet intertwiner exists only after an exact odd-channel projection

Section 15.10 left the geometric-to-arithmetic sheet relation as the equation

\[
\mathcal I\Theta_{\rm geom}=U\mathcal I.
\]

Receipt 187 now solves the finite linear-algebra part of that problem. Let
\(A\) be the permutation matrix induced by the angular antipode on the eight
triangular cuboctahedral faces, and let \(W=B_{167}\) be the actual
level-prime Atkin--Lehner permutation on the fifteen Brandt cells. The desired
equation is

\[
\boxed{W\mathcal I=\mathcal I A.}
\]

The two involutions do not have the same parity multiplicities. The four
antipodal face pairs give

\[
\dim V_{\rm face}^{+}=4,
\qquad
\dim V_{\rm face}^{-}=4.
\]

The Brandt involution fixes eleven cells and exchanges only the two pairs
\((4,6)\) and \((7,8)\) in zero-based indexing. Therefore

\[
\dim V_{\rm Brandt}^{+}=13,
\qquad
\dim V_{\rm Brandt}^{-}=2.
\]

Every intertwiner must preserve parity. Consequently its restriction to the
four-dimensional geometric odd space lands in a two-dimensional Brandt odd
space. Rank--nullity gives the exact obstruction

\[
\boxed{
\operatorname{rank}\mathcal I
\le
\min(4,13)+\min(4,2)=6,
\qquad
\dim\ker\mathcal I\ge2.
}
\]

In particular, there is no injective eight-face-to-fifteen-cell sheet
intertwiner. This is not a failed numerical search. It follows from the
representation multiplicities of the two exact involutions.

The bound is sharp. Receipt 187 constructs a rational rank-six matrix
\(\mathcal I\) satisfying \(W\mathcal I=\mathcal I A\). Its kernel consists
of precisely two antipode-odd face combinations. It can simultaneously be
chosen so that the constant face mode maps to the Brandt photon:

\[
\boxed{
\mathcal I\mathbf 1_8=\mathbf1_{15},
\qquad
(3I-B_2)\mathcal I\mathbf1_8=0.
}
\]

Thus the sheet-parity map is compatible with the row-sum Ward zero mode. The
Ward statement here is exact but limited: it says that the uniform even
geometric mode maps to the protected Brandt photon. Parity intertwining alone
does not derive an interacting gravitational Ward identity or force the other
even face contrasts to form a \(B_2\)-invariant sector.

The surviving odd quotient is even more specific. Choose any two geometric
odd directions that are not killed by the rank-six map. Their images are the
two Brandt differences

\[
e_4-e_6,
\qquad
e_7-e_8.
\]

These span the full \(W\)-odd sector, and receipt 187 verifies directly that

\[
(B_2^2+B_2-I)V^-_{\rm Brandt}=0.
\]

In the displayed odd basis the induced operator is

\[
\boxed{
B_{\rm odd}=
\begin{pmatrix}
0&-1\\
-1&-1
\end{pmatrix},
\qquad
\det(xI-B_{\rm odd})=x^2+x-1.
}
\]

The two surviving sheet-odd modes are therefore not merely mapped into an
arbitrary arithmetic subspace. They become exactly the two-dimensional golden
sector with eigenvalues \(1/\varphi\) and \(-\varphi\). The finite bridge now
has the form

\[
\boxed{
\frac{\{\text{four antipode-odd triangular-face modes}\}}
     {\{\text{two odd combinations removed by the projection}\}}
\ \cong\ 
\{\text{two golden Brandt modes}\}.
}
\]

This is a literal projection mechanism: the full angular face description has
more odd directions than the Brandt dynamics can carry, and two of them must
be identified or integrated out. It therefore sharpens the proposed
higher-dimensional-to-\(3+1\)-dimensional picture. The loss of directions is
not inferred from a dimension slogan; it appears as the unavoidable kernel of
an exact equivariant map.

What the algebra does not select is which two of the four geometric odd modes
belong in that kernel. The explicit receipt chooses a rational pair to prove
the rank-six bound is attainable, but a different choice is related by a
change of basis in the geometric odd space. A physical selection rule must
come from additional structure: the shear/compression channel tensor, the
face incidence geometry, the complex closure phase, the Kerr rotation axis,
or the boundary action. Until one of those selects a two-dimensional quotient,
the bridge is exact but non-canonical.

Receipt 187 contains 44 passing exact checks. It establishes the parity
multiplicities, the impossibility of an injective intertwiner, the sharp
rank-six bound, an explicit maximal intertwiner, photon/Ward compatibility,
and the golden induced dynamics on the surviving odd quotient. Physical CPT,
the null metric, the global \(S^2\), and the quotient-selection law remain
open.

#### 15.11.1 The pentagonal--hexagonal--cubic--sheet cascade selects the kernel

The preceding conclusion treated the choice of two killed odd face modes as
non-canonical because it used only the two involutions. The packing cascade
adds the missing geometric datum. In the physical order proposed here, the
cell passes through

\[
\boxed{
\text{pentagonal}
\longrightarrow
\text{hexagonal}
\longrightarrow
\text{cubic/FCC}
\longrightarrow
\text{sheet}.
}
\]

Receipt 188 audits the exact finite geometry at all four labels. The golden
jitterbug state is an icosahedron: each of its twelve vertices has five
nearest neighbours, giving the local pentagonal coordination. The FCC
nearest-neighbour shell contains six vectors perpendicular to the
\([111]\) direction. They form a six-cycle and are exactly the \(A_2\) root
hexagon. At the cubic/FCC jitterbug state, the twelve vertices form the
cuboctahedron and have degree four. Finally, the tetrahedral matter endpoint
has rank two, and its six oriented in-plane difference roots are the same
\(A_2\) hexagon.

These coordination numbers are not spatial ranks. Degree five at the
icosahedral endpoint and degree four at the cuboctahedral and octahedral
configurations are graph facts. The later \(2,3,5\) notation labels phases
using different exact invariants; it is not a ladder of three spatial ranks.
Keeping those meanings separate removes the apparent conflict between graph
degree, phase label and spatial dimension.

These facts verify the four geometries. They do not yet derive the temporal
order from a common free energy; that ordering remains the proposed physical
packing cascade.

The crucial additional fact is that the eight triangular faces of the FCC
cuboctahedron have outward normals

\[
(\pm1,\pm1,\pm1),
\]

the eight vertices of a cube. Odd functions on these cube vertices form a
four-dimensional space with the exact basis

\[
\boxed{
V^-_{\rm cubic}
=\operatorname{span}\{x,y,z,xyz\}.
}
\]

Choosing the hexagonal \([111]\) axis decomposes this space as

\[
\boxed{
V^-_{\rm cubic}
=
\underbrace{\operatorname{span}\{x-y,y-z\}}_{\text{transverse hexagonal plane}}
\oplus
\underbrace{\operatorname{span}\{x+y+z\}}_{\text{longitudinal}}
\oplus
\underbrace{\operatorname{span}\{xyz\}}_{\text{pseudoscalar}}.
}
\]

The cyclic rotation \(x\mapsto y\mapsto z\mapsto x\) has order three,
preserves the transverse plane, and fixes the longitudinal and pseudoscalar
lines. Thus the hexagonal layer supplies a symmetry-defined two-dimensional
subspace. It is no longer necessary to choose two arbitrary face-pair
differences.

Receipt 188 constructs the corresponding maximal sheet intertwiner. It kills
exactly

\[
\boxed{
\ker\mathcal I
=\operatorname{span}\{x+y+z,xyz\},
}

while

\[
\boxed{
\mathcal I\operatorname{span}\{x-y,y-z\}
=V^-_{\rm golden}.
}

The constant face mode still maps to the Brandt photon and obeys the row-sum
Ward identity. On the two transverse survivors the induced Brandt operator is
again

\[
B_{\rm odd}
=\begin{pmatrix}0&-1\\-1&-1\end{pmatrix},
\qquad
\chi_{B_{\rm odd}}(X)=X^2+X-1.
\]

Therefore the packing cascade resolves the ambiguity left by receipt 187,
conditional only on the physical selection of the \([111]\) hexagonal axis:

\[
\boxed{
\begin{array}{c}
\text{cubic antipode-odd modes }\{x,y,z,xyz\}\\
\downarrow\ \text{hexagonal }[111]\text{ selection}\\
\text{discard longitudinal }(x+y+z)\text{ and pseudoscalar }(xyz)\\
\downarrow\\
\text{two transverse sheet modes }\{x-y,y-z\}\\
\cong\\
\text{two golden Brandt modes.}
\end{array}
}
\]

This is the precise sense in which the packing becomes a sheet rather than
all of three-dimensional space simply disappearing. The longitudinal normal
mode is lost, the orientation pseudoscalar is lost, and a two-dimensional
transverse \(A_2\) sector remains. The photon is the uniform even mode riding
that surviving layer; the golden pair is its sheet-odd arithmetic sector.

Receipt 188 passes 40 exact checks. What remains open is the common dynamical
functional that forces the stage order, calibrates its transition points to
Kerr--Newman compression, and turns the final rank-two \(A_2\) layer into a
null Lorentzian horizon with the Turok boundary action.

### 15.12 The clean geometry dictionary and a \(5\to3\to2\) phase model

The correction to the earlier wording is structural: arithmetic level,
lattice rank, graph degree, vertex count and spatial rank are different
invariants. The clean dictionary is

| object | exact meaning | geometry |
|---|---|---|
| \(167\) | arithmetic level of \(B_2(167)\) | fifteen-state lattice; not one polyhedron |
| \(E_8\) | parent lattice | rank \(8\), 240 roots |
| icosahedron | golden/pentagonal phase | twelve vertices, degree \(5\), spatial rank \(3\); \(t=\varphi\) or the similar \(t=\varphi^{-1}\) form |
| cuboctahedron | FCC balanced saddle | twelve vertices, degree \(4\), spatial rank \(3\); \(t=1\) |
| octahedron | compressed jitterbug endpoint | six distinct vertices, degree \(4\), spatial rank \(3\); \(t=0\) |
| \(A_2\) sheet | flattened tetrahedron | spatial rank \(2\), sixfold hexagonal coordination |

The Miller-plane statement can now be made without overloading notation. In the
[IUCr convention](https://dictionary.iucr.org/Miller_indices), \((hkl)\) is a plane,
\(\{hkl\}\) is its symmetry-equivalent family and \([uvw]\) is a direct-lattice
direction. A plane in the \([111]\) zone satisfies \(h+k+l=0\). The three unoriented
primitive \(\{110\}\)-type orientations are represented by
\((1\bar10),(01\bar1),(\bar101)\); their six oriented normals form the rank-two
\(A_2\) root hexagon in the transverse \((111)\) plane. Separately, the directions
\([110],[101],[011]\) are pairwise at \(60°\), sum to \(2[111]\), and project into
\((111)\) as a \(120°\) triple. Receipt 197 verifies these statements in sixteen exact
rational checks. It does not identify the plane orientations or projected directions
with physical colors, Kerr spins, or Brandt-graph color classes.

The proposed sequence is therefore

\[
\boxed{
\text{icosahedral/golden }5
\longrightarrow
\text{cuboctahedral/FCC }3
\longrightarrow
\text{triangular sheet }2.
}
\]

These numbers are phase labels, not a single rank invariant. The golden label
\(5\) is supported by \(\operatorname{disc}(X^2+X-1)=5\), while the
icosahedron itself remains spatial rank three. The label \(3\) denotes the
three-dimensional FCC cell; its cuboctahedral saddle and octahedral endpoint
both remain spatial rank three. The actual spatial rank loss occurs only when
the tetrahedral height vanishes and the \(A_2\) sheet is reached. Rank eight
belongs to the parent \(E_8\) lattice.

The arithmetic object is separate again. On \(B_2(167)\), normalized Ricci
surgery gives \(15=12+3\). The twelve-state core is interpreted as carrying
the cuboctahedral cell geometry and three states are shed. Thus level 167
contains the cell geometry under that identification; it is not itself an
icosahedron, cuboctahedron or octahedron.

This also explains why the one-parameter jitterbug alone cannot contain the
whole proposed sequence. Receipt 189 computes all of its pair-distance
classes. At \(t=\varphi\) its nearest-neighbour graph has degree five. For
\(1\le t<\varphi\), including the cuboctahedral endpoint \(t=1\), it has
degree four. It never has a degree-six full-cell stage. The hexagon must be
the \([111]\)-transverse layer selected inside the cell, not another value of
the same full-cell coordinate.

One minimal phase-field model now realizes the corrected phase-label sequence. Define
the dimensionless Kerr--Newman load and discriminant

\[
u=\left(\frac{J}{M^2}\right)^2+\left(\frac{Q}{M}\right)^2,
\qquad
\delta_{\rm KN}=1-u,
\]

and introduce a pre-extremal threshold \(0<\mu<1\). On the phase simplex
\(p_5+p_3+p_2=1\), \(p_r\ge0\), take the three branch energies

\[
\epsilon_5=0,
\qquad
\epsilon_3=2(\mu-u),
\qquad
\epsilon_2=2\mu+1-3u,
\]

and the free energy

\[
\boxed{
\mathcal F_{\rm phase}
=p_5\epsilon_5+p_3\epsilon_3+p_2\epsilon_2
+A(p_5p_3+p_5p_2+p_3p_2),
\qquad A>0.
}
\]

The slopes \(0,2,3\) are an affine constitutive choice; they are not a count
of spatial dimensions lost. Once chosen, the
ordering is exact because

\[
\epsilon_3-\epsilon_5=2(\mu-u),
\qquad
\epsilon_2-\epsilon_3=1-u=\delta_{\rm KN}.
\]

The linear term is a convex combination of the branch energies, while the
mixing barrier is nonnegative and vanishes at the three pure phases.
Therefore the global lower envelope is

\[
\boxed{
\begin{array}{ccl}
u<\mu     &:& \text{golden/icosahedral phase 5; spatial rank 3},\\
\mu<u<1  &:& \text{cuboctahedral/FCC phase 3; spatial rank 3},\\
u>1      &:& \text{triangular-sheet phase 2; spatial rank 2}.
\end{array}}
\]

At \(u=\mu\) phases 5 and 3 coexist. At \(u=1\), phases 3 and 2 coexist.
Thus the final transition is fixed
to Kerr--Newman extremality without assigning the unresolved earlier
threshold \(\mu\) a numerical value.

The phase label can be connected to the actual tetrahedral height mode. Let

\[
y=\sqrt{1+2s^2},
\qquad
\Gamma_c=4(\sqrt3-1),
\qquad
\Gamma(u)=\Gamma_c\frac{u-\mu}{1-\mu},
\]

where the spring normalization is \(k=1\). The three-spring normal energy is

\[
\mathcal F_s=(y-\sqrt3)^2+\frac{\Gamma(u)}4(y^2-1).
\]

Completing the square gives the preferred value

\[
y_*(u)=\frac{4\sqrt3}{4+\Gamma(u)}.
\]

It starts at \(y_*(\mu)=\sqrt3\), hence \(s_*(\mu)=1\), and reaches
\(y_*(1)=1\), hence \(s_*(1)=0\). Most importantly, the exact sheet Hessian is

\[
\boxed{
\left.\frac{\partial^2\mathcal F_s}{\partial s^2}\right|_{s=0}
=-\frac{4(\sqrt3-1)}{1-\mu}\,\delta_{\rm KN}.
}
\]

The normal mode is therefore soft exactly at \(u=1\). This closes the
previous algebraic gap inside the stated elastic completion: the
three-dimensional packing normal loses stability at the same point at which the Kerr--Newman horizon
polynomial develops a double root.

A dissipative field equation can be written without leaving the phase
simplex:

\[
\dot p_i=-M_p p_i\left(
\frac{\partial\mathcal F}{\partial p_i}
-\sum_jp_j\frac{\partial\mathcal F}{\partial p_j}
\right),
\qquad
\dot s=-M_s\frac{\partial\mathcal F}{\partial s}.
\]

It preserves \(\sum_i p_i=1\), and \(\dot{\mathcal F}\) is minus a weighted
gradient variance together with \(-M_s(\partial_s\mathcal F)^2\). The free
energy is therefore a Lyapunov function for positive mobilities.

Receipt 189 passes 34 exact checks. What is solved is the consistent
\(5\to3\to2\) phase model, the global lower envelope, the continuous height
branch, and the exact proportionality of its sheet Hessian to
\(\delta_{\rm KN}\). What is not solved is the microscopic derivation of
\(\mu\), the linear \(\Gamma(u)\) coupling, or the affine phase-branch energies
from the Brandt/Ricci dynamics. Nor does this Euclidean phase field by itself
provide the null metric, global horizon gluing, or Einstein's equations.

### 15.13 \(E_8\) is the rank-eight parent; higher channels are \(2,3,5\) resonance embeddings

The reason the framework begins with \(E_8\) is now visible without mixing
its lattice rank with the \(2,3,5\) phase labels. \(E_8\) is the rank-eight
parent lattice on which the golden cut-and-project operation acts. Higher
\(2,3,5\)-smooth channels are resonance embeddings built from the indicated
Hecke generators; they are not successive spatial ranks.

Let \(R_\parallel\) and \(R_\perp\) be the exact Elser--Sloane matrices over
\(\mathbb Q(\sqrt5)\), and define

\[
P_\parallel=\frac{R_\parallel^TR_\parallel}{5+\sqrt5},
\qquad
P_\perp=\frac{R_\perp^TR_\perp}{5-\sqrt5}.
\]

Receipt 190 verifies

\[
P_\parallel^2=P_\parallel,
\quad
P_\perp^2=P_\perp,
\quad
P_\parallel+P_\perp=I_8,
\quad
\operatorname{rank}P_\parallel
=\operatorname{rank}P_\perp=4.
\]

All 240 \(E_8\) roots split under the parallel projection into exactly two
120-root \(H_4\) shells with squared radii \(4\) and \(4\varphi^2\). The
icosian shell operator

\[
M_\varphi=\varphi P_\parallel+\bar\varphi P_\perp
\]

has rational entries and satisfies

\[
\boxed{
M_\varphi^2=M_\varphi+I,
\qquad
\chi_{M_\varphi}(X)=(X^2-X-1)^4.
}
\]

It maps the inner 120-root shell bijectively to the outer 120-root shell. This
is the exact geometric meaning of a higher-dimensional golden embedding: the
two visible shells are conjugate projections of one rank-eight parent root
system.

The arithmetic resonance statement is separate but compatible. On the
level-167 Brandt module, the three primitive operators

\[
T_2,\qquad T_3,\qquad T_5
\]

commute exactly. For \(p\in\{2,3,5\}\), their prime powers obey the weight-two
Hecke recurrence

\[
\boxed{
T_pT_{p^r}=T_{p^{r+1}}+pT_{p^{r-1}}.
}
\]

For coprime indices the operators multiply. Hence every \(2,3,5\)-smooth
channel is generated by the primitive triple:

\[
\boxed{
T_{2^a3^b5^c}=T_{2^a}T_{3^b}T_{5^c}.
}
\]

Receipt 190 verifies this matrix identity for all 60 exponent triples
\(0\le a\le4\), \(0\le b\le3\), \(0\le c\le2\), reaching index \(10800\).
It also checks pairwise commutativity of representative higher composite
channels. These higher channels are therefore resonance embeddings between
the primitive \(2,3,5\) channels; they are not additional independent ranks.

Complex time makes the same structure transparent on a simultaneous
eigenmode. If \(n=2^a3^b5^c\), then

\[
\boxed{
n^{-i\tau}
=2^{-ai\tau}3^{-bi\tau}5^{-ci\tau}.
}
\]

The higher phase is a character of the three-dimensional exponent lattice.
Resonance means phase locking among those three primitive angles. Projection
and resonance therefore play different roles:

\[
\boxed{
E_8
\xrightarrow{\;P_\parallel\oplus P_\perp\;}
H_4\oplus\varphi H_4,
\qquad
(2,3,5)
\xrightarrow{\;\text{Hecke products and complex-time phase locking}\;}
2^a3^b5^c.
}
\]

The exact result does not identify Hecke index with spatial dimension, nor
does it derive \(3+1\)-dimensional Lorentzian gravity from \(E_8\). It shows
the narrower and useful statement: an explicit \(E_8\) golden projection
exists, and within the finite arithmetic dynamics every tested higher
\(2,3,5\)-smooth channel is generated from the primitive commuting triple.
The physical dictionary joining those exact structures remains an
identification to be derived from the lattice action.

### 15.14 Euler is the conservative core of the packing field equations

The previous section supplied a phase free energy but not a transport law.
The OpenAI comparison identifies the missing conservative equation. Their
Euler paper studies

\[
\partial_t\mathbf v+(\mathbf v\cdot\nabla)\mathbf v+\nabla\Pi=0,
\qquad \nabla\cdot\mathbf v=0,
\]

while their Navier--Stokes paper adds viscosity and, in the blowup
construction, a smooth external force. The nonlinear material derivative

\[
D_t=\partial_t+\mathbf v\cdot\nabla
\]

is therefore the correct place to couple the packing variables to motion.
The earlier overdamped equation is not a replacement for Euler. It is the
relaxational part of a coupled Euler--phase or Navier--Stokes--phase system.

#### 15.14.1 Local fields and chemical potentials

Let

\[
\Phi=(p_5,p_3,p_2,s,u),
\qquad
p_5+p_3+p_2=1,
\qquad p_r\ge0,
\]

where \(p_r\) are the local rank-phase fractions, \(s\) is the signed
tetrahedral height, and \(u\) is a candidate local compression load. To avoid
confusing the transition parameter with a chemical potential, denote the
pre-extremal threshold by (\mu_\star). The local free-energy density is

\[
\begin{aligned}
f={}&\frac{K_p}{2}\sum_{r\in\{5,3,2\}}|\nabla p_r|^2
+\frac{K_s}{2}|\nabla s|^2
+\frac{K_u}{2}|\nabla u|^2+U(u)+V(p,s,u),\\[2mm]
V={}&2(\mu_\star-u)p_3+(2\mu_\star+1-3u)p_2\\
&+A(p_5p_3+p_5p_2+p_3p_2)\\
&+\left(\sqrt{1+2s^2}-\sqrt3\right)^2
+\frac12\Gamma(u)s^2,\\[1mm]
\Gamma(u)={}&4(\sqrt3-1)\frac{u-\mu_\star}{1-\mu_\star}.
\end{aligned}
\]

The new term \(U(u)\) is deliberately left open. It is required if \(u\) is
to be a dynamical local field rather than an externally imposed global load.
The phase chemical potentials (\zeta_a=\delta F/\delta\Phi_a) are now
explicit:

\[
\begin{aligned}
\zeta_5={}&-K_p\Delta p_5+A(p_3+p_2),\\
\zeta_3={}&-K_p\Delta p_3+2(\mu_\star-u)+A(p_5+p_2),\\
\zeta_2={}&-K_p\Delta p_2+2\mu_\star+1-3u+A(p_5+p_3),\\
\zeta_s={}&-K_s\Delta s+s\left[
4\left(1-\frac{\sqrt3}{\sqrt{1+2s^2}}\right)+\Gamma(u)
\right],\\
\zeta_u={}&-K_u\Delta u+U'(u)-2p_3-3p_2
+\frac{2(\sqrt3-1)}{1-\mu_\star}s^2.
\end{aligned}
\]

The coefficients (-2p_3-3p_2) are not fitted anew. They are the derivative
of the rank-branch energy with respect to the load. The last term in
(\zeta_u) is the derivative of the sheet stiffness. At (s=0), the
linearized height equation retains the exact mass squared

\[
m_s^2(u)
=-\frac{4(\sqrt3-1)}{1-\mu_\star}(1-u).
\]

#### 15.14.2 The coupled Euler--phase and Navier--Stokes--phase equations

The thermodynamically closed incompressible system is

\[
\boxed{
\begin{aligned}
\nabla\cdot\mathbf v&=0,\\
D_t\mathbf v-\nu\Delta\mathbf v+\nabla\Pi
&=\sum_{r\in\{5,3,2\}}\zeta_r\nabla p_r
+\zeta_s\nabla s+\zeta_u\nabla u,\\
D_t p_r&=-M_p p_r(\zeta_r-\bar\zeta),
\qquad \bar\zeta=\sum_jp_j\zeta_j,\\
D_t s&=-M_s\zeta_s,\\
D_t u&=-M_u\zeta_u.
\end{aligned}}
\]

The replicator form of the \(p_r\) equation is not cosmetic. It preserves the
simplex exactly:

\[
D_t(p_5+p_3+p_2)=0.
\]

It also gives the nonnegative chemical variance

\[
\operatorname{Var}_p(\zeta)
=\sum_rp_r\zeta_r^2-\left(\sum_rp_r\zeta_r\right)^2
=\sum_{r<q}p_rp_q(\zeta_r-\zeta_q)^2.
\]

The right side of the momentum equation is the internal phase force. For a
scalar field with gradient coefficient \(K_a\), define

\[
\tau^{(a)}_{ij}
=K_a\partial_i\Phi_a\partial_j\Phi_a
-\delta_{ij}\left(
\frac{K_a}{2}|\nabla\Phi_a|^2+V_a
\right).
\]

The exact differential identity is

\[
\boxed{
-\partial_j\tau^{(a)}_{ij}
=\zeta_a\partial_i\Phi_a.
}
\]

Thus the fluid is not being pushed by an arbitrary new force: it exchanges
momentum with the packing stress. A gradient change in the stress can be
absorbed into the incompressibility pressure, so this is the usual
Korteweg/Eshelby force up to pressure convention.

On a periodic domain, or for fields decaying sufficiently rapidly, the
coupling has the exact total-energy law

\[
\boxed{
\frac{d}{dt}\int\left(\frac12|\mathbf v|^2+f\right)d^3x
=-\int\left[
\nu|\nabla\mathbf v|^2
+M_p\operatorname{Var}_p(\zeta)
+M_s\zeta_s^2
+M_u\zeta_u^2
\right]d^3x.
}
\]

The proof is the missing closure. Phase advection contributes
(-\sum_a\zeta_a\mathbf v\cdot\nabla\Phi_a) to (dF/dt). The internal
phase force contributes the opposite quantity to the kinetic-energy rate.
They cancel exactly. Viscosity and the three mobilities then appear only as
nonpositive squares.

There are three controlled limits:

1. When (\nu=M_p=M_s=M_u=0), the system is conservative Euler transport
   with advected packing fields and internal stress exchange.
2. When the packing fields are homogeneous or at chemical equilibrium, the
   internal force vanishes and the velocity obeys the unforced incompressible
   Euler equation used in the OpenAI Euler result.
3. When (\nu>0), the momentum equation is Navier--Stokes with a structured
   smooth force if the packing fields remain smooth. This is analogous in
   form to the forced OpenAI construction, but their force is prescribed and
   engineered to cancel a singular residual; the present force is determined
   by the phase dynamics. No equivalence between the two constructions is
   claimed.

Taking a divergence determines the nonlocal pressure:

\[
\boxed{
\Delta\Pi
=\nabla\cdot\left(
\sum_a\zeta_a\nabla\Phi_a
\right)
-\operatorname{tr}\left[(\nabla\mathbf v)^2\right].
}
\]

Taking a curl gives the vorticity equation

\[
\boxed{
D_t\boldsymbol\omega
=(\boldsymbol\omega\cdot\nabla)\mathbf v
+\nu\Delta\boldsymbol\omega
+\sum_a\nabla\zeta_a\times\nabla\Phi_a,
\qquad \boldsymbol\omega=\nabla\times\mathbf v.
}
\]

The first term is the Euler vortex-stretching mechanism emphasized in the
OpenAI construction. The last term is the precise additional vorticity source
from misaligned lattice gradients and chemical-potential gradients. It
vanishes for homogeneous phases and for locally aligned gradients.

#### 15.14.3 Covariant gravitational equation and the Bianchi test

The same scalar sector has a direct generally covariant completion. With
Lorentzian metric (g_{\mu\nu}), introduce

\[
\boxed{
S=\int d^4x\sqrt{-g}\left[
\frac{R-2\Lambda}{2\kappa}
-\frac12\sum_aK_a\nabla_\mu\Phi_a\nabla^\mu\Phi_a
-W(\Phi)
+\lambda(p_5+p_3+p_2-1)
\right]+S_{\rm other}.
}
\]

Variation with respect to the metric gives

\[
\boxed{
G_{\mu\nu}+\Lambda g_{\mu\nu}
=\kappa\left(T^{\Phi}_{\mu\nu}+T^{\rm other}_{\mu\nu}\right),
}
\]

where

\[
T^{\Phi}_{\mu\nu}
=\sum_aK_a\partial_\mu\Phi_a\partial_\nu\Phi_a
-g_{\mu\nu}\left[
\frac12\sum_aK_a(\partial\Phi_a)^2+W(\Phi)
\right].
\]

The height and load equations are

\[
K_s\Box s-\frac{\partial W}{\partial s}=0,
\qquad
K_u\Box u-\frac{\partial W}{\partial u}=0.
\]

The constrained phase equations are

\[
K_p\Box p_r-\frac{\partial W}{\partial p_r}+\lambda=0,
\qquad \sum_rp_r=1,
\]

together with the Kuhn--Tucker boundary conditions when a phase fraction
reaches (p_r=0). These conservative Lorentzian equations and the dissipative
Euler--phase system above are two regimes of the same proposed energy; an
ordinary single-copy Lorentzian action does not by itself generate viscosity
or positive relaxation.

The Bianchi identity now provides a sharp falsifier. If all
spacetime-dependent fields in \(W\) are varied, their equations imply

\[
\nabla^\mu T^{\Phi}_{\mu\nu}=0
\]

up to exchanges with \(T^{\rm other}_{\mu\nu}\). But if \(u(x)\) is inserted
as an external nonconstant Kerr--Newman load and is not varied, then even when
the \(p_r\) and \(s\) equations hold,

\[
\boxed{
\nabla^\mu T^{\Phi}_{\mu\nu}
=-\frac{\partial W}{\partial u}\,\nabla_\nu u.
}
\]

This is generally nonzero. The global quantity

\[
u=\left(\frac{J}{M^2}\right)^2+\left(\frac{Q}{M}\right)^2
\]

is built from asymptotic conserved charges of a stationary spacetime. It is
not automatically a local scalar field. Treating it as \(u(x)\) without a
Maxwell/rotation current or its own equation violates the conservation law
required by Einstein's equation.

There are therefore two legitimate next routes:

- derive \(u\) from a local Maxwell sector and a rotational current, so that
  the phase stress exchanges energy-momentum with those fields and the total
  stress is conserved; or
- promote \(u\) to a genuine compression field with kinetic coefficient
  \(K_u\), potential \(U(u)\), and a calibrated map from its conserved charge
  to the Kerr--Newman value.

Receipt 191 passes 20 exact symbolic checks. It derives the chemical
potentials, simplex preservation, Euler/phase work cancellation, total energy
dissipation, the phase-stress force identity, pressure equation, vorticity
source, covariant scalar stress, and the external-load conservation
obstruction for the stated model. The equations are now closed as a candidate
continuum theory. They are not yet the field equations of the thesis as a
fundamental theory because \(K_a\), \(U(u)\), \(\kappa\), the equation of
state, and the Brandt/\(E_8\)-to-continuum map remain underived.

### 15.15 Maxwell closes the charge exchange, but does not manufacture the Kerr load

Receipt 191 isolated a real obstruction rather than a missing piece of notation:
the global stationary quantity

\[
u_{\rm KN}=\left(\frac{J}{M^2}\right)^2+
\left(\frac{Q}{M}\right)^2
\]

cannot be declared to be a spacetime field. The symbols \(M\), \(J\), and \(Q\)
are conserved charges defined only after boundary conditions and, for \(J\),
an asymptotic or exact rotational symmetry have been specified. Receipt 192
therefore does **not** define a local \(u_{\rm KN}(x)\). It asks the narrower
question that can be answered without inserting the desired result: can the
electromagnetic part of the load be added to the phase action while preserving
the Bianchi conservation law?

#### 15.15.1 Independent fields and the common action

Take the independent fields to be

\[
g_{\mu\nu},\qquad A_\mu,\qquad
\Phi^a=(p_5,p_3,p_2,s,u),\qquad \chi,
\]

where \(\chi\) denotes any charged matter. Define

\[
F_{\mu\nu}=2\nabla_{[\mu}A_{\nu]}.
\]

No component of \(F\) is defined from \(u\), and \(u\) is not defined from a
charge. The generally covariant action is

\[
\boxed{
\begin{aligned}
S={}&\int d^4x\sqrt{-g}\left[
\frac{R-2\Lambda}{2\kappa}
-\frac12\sum_aK_a\nabla_\mu\Phi^a\nabla^\mu\Phi^a
-W(\Phi)
-\frac14Z(\Phi)F_{\rho\sigma}F^{\rho\sigma}
+\lambda C(p)
\right]\\
&+S_\chi[g,A,\chi],
\qquad C(p)=p_5+p_3+p_2-1.
\end{aligned}}
\]

The function \(Z(\Phi)\) is deliberately arbitrary. Choosing \(Z\) is part of
the future microscopic matching problem; the conservation proof cannot depend
on fitting it to the Kerr--Newman bound. The same is true of \(W\), except that
its phase branch and sheet terms are the constitutive potential already made
explicit in Receipts 189 and 191.

Variation of (A_\mu) gives

\[
\boxed{\nabla_\mu\!\left(ZF^{\mu\nu}\right)=J^\nu,}
\]

where the sign of (J^\nu) is fixed by this equation and by the variation of
(S_\chi). Variation of each unconstrained scalar gives

\[
\boxed{
E_a:=K_a\Box\Phi^a-W_{,a}
-\frac14Z_{,a}F_{\rho\sigma}F^{\rho\sigma}=0.
}
\]

For (p_5,p_3,p_2), the term (+\lambda\) is added to this equation and the
constraint \(C(p)=0\) is imposed. Differentiating the constraint gives
(sum_r\nabla_\nu p_r=0), so the multiplier contributes
(lambda\sum_r\nabla_\nu p_r=0) to stress conservation. The multiplier is
not chosen to cancel an electromagnetic term.

Metric variation gives

\[
G_{\mu\nu}+\Lambda g_{\mu\nu}
=\kappa\left(
T^\Phi_{\mu\nu}+T^{\rm EM}_{\mu\nu}+T^\chi_{\mu\nu}
\right),
\]

with

\[
T^{\rm EM}_{\mu\nu}
=Z\left(F_{\mu\rho}F_\nu{}^\rho
-\frac14g_{\mu\nu}F_{\rho\sigma}F^{\rho\sigma}\right)
\]

and the scalar stress from Receipt 191.

#### 15.15.2 The off-shell identity

Antisymmetry of \(F\) and the homogeneous Maxwell identity

\[
\nabla_{[\alpha}F_{\beta\gamma]}=0
\]

give the tensor identity

\[
\boxed{
\nabla^\mu T^{\rm EM}_{\mu\nu}
=F_{\nu\rho}\nabla_\mu(ZF^{\mu\rho})
-\frac14F_{\rho\sigma}F^{\rho\sigma}\nabla_\nu Z.
}
\]

This is off shell: the inhomogeneous Maxwell equation has not yet been used.
Write its residual as

\[
E_A^\rho:=\nabla_\mu(ZF^{\mu\rho})-J^\rho.
\]

Then

\[
\nabla^\mu T^{\rm EM}_{\mu\nu}
=F_{\nu\rho}J^\rho+F_{\nu\rho}E_A^\rho
-\frac14F^2\nabla_\nu Z.
\]

The scalar stress has the independent off-shell identity

\[
\nabla^\mu T^\Phi_{\mu\nu}
=\sum_a(K_a\Box\Phi^a-W_{,a})\nabla_\nu\Phi^a.
\]

Because

\[
\nabla_\nu Z=\sum_aZ_{,a}\nabla_\nu\Phi^a,
\]

substitution of the displayed scalar Euler--Lagrange residual gives

\[
\nabla^\mu T^\Phi_{\mu\nu}
=\sum_aE_a\nabla_\nu\Phi^a
+\frac14F^2\nabla_\nu Z.
\]

The electromagnetic \(Z\)-gradient term and the scalar \(Z\)-gradient term
therefore cancel without choosing the function \(Z\). Diffeomorphism invariance
of the charged-matter action gives its corresponding balance in this sign
convention,

\[
\nabla^\mu T^\chi_{\mu\nu}
=-F_{\nu\rho}J^\rho+R_{\chi,\nu},
\]

where (R_{\chi,\nu}=0) is the matter equation-of-motion residual. Adding the
three identities leaves every assumption visible:

\[
\boxed{
\nabla^\mu
\left(T^{\rm EM}_{\mu\nu}+T^\Phi_{\mu\nu}+T^\chi_{\mu\nu}\right)
=F_{\nu\rho}E_A^\rho
+\sum_aE_a\nabla_\nu\Phi^a+R_{\chi,\nu}.
}
\]

Only after the Maxwell, scalar, and matter equations are separately imposed
does the right-hand side vanish. The contracted Bianchi identity is then
compatible with the Einstein equation:

\[
\boxed{
\nabla^\mu
\left(T^{\rm EM}_{\mu\nu}+T^\Phi_{\mu\nu}+T^\chi_{\mu\nu}\right)=0.
}
\]

#### 15.15.3 What charge has actually been localized

Taking a divergence of the Maxwell equation gives current conservation,

\[
\nabla_\nu J^\nu=0,
\]

because the contraction of commuting second derivatives with the antisymmetric
tensor (ZF^{\mu\nu}) vanishes, with the standard curvature terms cancelling.
In a source-free region, the flux

\[
\boxed{
Q[S]=\frac{1}{4\pi}\int_S Z(\Phi)\,{*F}
}
\]

is consequently unchanged under deformations of \(S\) through homologous
surfaces. This is the correct local-to-global direction: the local fields
(A_\mu) and (Phi^a) determine a conserved surface charge. A global charge
was not divided by a global mass and then relabelled as a local field.

This completes the **charge stress-exchange sector** of the effective action.
It does not complete the Kerr--Newman dictionary. In particular:

1. \(Q[S]\) is a surface charge, not a local scalar \(Q(x)\).
2. The mass \(M\) requires an asymptotic or quasi-local gravitational charge
   construction and suitable boundary conditions.
3. The angular momentum \(J\) requires axial symmetry, an asymptotic rotation
   generator, or an additional local rotational field with a Noether current.
4. No equation here implies
   (u=(Q/M)^2+(J/M^2)^2).
5. No equation here implies the extremal condition
   (M^4-M^2Q^2-J^2=0).

#### 15.15.4 Exact verification and the no-smuggling audit

Receipt 192 represents the six independent components of (F_{\mu\nu}), all
twenty-four first derivatives \(\partial_\alpha F_{\mu\nu}\), \(Z\), and all
four components of (partial_\alpha Z) by independent polynomial variables
in \(3+1\)-dimensional Minkowski space. It constructs \(T^\mu{}_\nu\) directly,
differentiates it by the product rule, and checks all four components of the
off-shell identity modulo exactly the four independent relations
(partial_{[\alpha}F_{\beta\gamma]}=0).

The negative control is important: before reduction by those four relations,
at least one residual is a nonzero polynomial. Thus the calculation uses the
homogeneous Maxwell equation; it did not silently define the derivative data
so that the target identity was already true. A second independent-jet
calculation checks the scalar stress divergence. Only the final bookkeeping
step sets the separately named residuals \(E_A\), \(E_a\), and \(R_\chi\) to
zero. It also checks current conservation from symmetric second derivatives
contracted with an antisymmetric tensor and verifies that the phase multiplier
vanishes only on the tangent space of the simplex constraint.

All 21 exact symbolic checks pass, and the JSON receipt records the source
SHA-256. The status is:

- **Theorem for the stated action:** the off-shell stress identities and the
  on-shell total conservation law.
- **Computation:** the four component reductions from independent polynomial
  jets and the accompanying negative controls.
- **Identification:** reading \(\Phi\) as the packing fields and \(u\) as a
  compression order parameter.
- **Open:** deriving \(Z\), \(W\), and the kinetic coefficients from the
  \(E_8\)/Brandt lattice; constructing rotation; mapping local solutions to
  \((M,J,Q)\); recovering the Kerr--Newman family and its extremal bound; fixing
  \(\kappa\); and quantizing the resulting theory.

The next non-smuggled step is therefore not to write \(J(x)\). It is to choose
an independently motivated rotational degree of freedom, derive its Noether
current and stress tensor from the same action, and only then ask whether its
stationary integrated charge agrees with Kerr angular momentum.

### 15.16 Rotation is a symmetry charge, not another local scalar

The Maxwell calculation shows how a local field produces a global charge. The
rotational construction must follow the same direction. In general relativity,
angular momentum is not a scalar density that exists on every spacetime. It is
defined relative to rotational symmetry and boundary structure. Receipt 193
therefore introduces no field called \(J(x)\). It asks what follows if a solution
of the coupled equations has stationary and axial Killing fields.

#### 15.16.1 Killing currents and the off-shell residual

Let the symmetric total stress from Receipt 192 be

\[
T_{\mu\nu}=T^\Phi_{\mu\nu}+T^{\rm EM}_{\mu\nu}+T^\chi_{\mu\nu}
\]

and retain its equation residual

\[
E_\nu:=\nabla_\mu T^\mu{}_{\nu}.
\]

For any vector field (k^\mu), define

\[
j_k^\mu=T^\mu{}_{\nu}k^\nu.
\]

Its divergence is the product-rule identity

\[
\nabla_\mu j_k^\mu
=E_\nu k^\nu+T^{\mu\nu}\nabla_\mu k_\nu.
\]

If \(k\) is Killing,

\[
\nabla_{(\mu}k_{\nu)}=0,
\]

then (\nabla_\mu k_\nu) is antisymmetric. Because (T^{\mu\nu}) is symmetric,

\[
T^{\mu\nu}\nabla_\mu k_\nu
=\frac12T^{\mu\nu}
\left(\nabla_\mu k_\nu+\nabla_\nu k_\mu\right)=0.
\]

Therefore

\[
\boxed{\nabla_\mu j_k^\mu=E_\nu k^\nu.}
\]

The current is conserved only when two separately stated conditions hold:
the total stress equation \(E_\nu=0\), and the Killing equation for \(k\).
Neither follows from naming the vector field.

Suppose the solved spacetime possesses a stationary Killing field
(\xi^\mu) and an axial Killing field (\psi^\mu). With sign conventions

\[
e^\mu=-T^\mu{}_{\nu}\xi^\nu,
\qquad
\ell^\mu=T^\mu{}_{\nu}\psi^\nu,
\]

the corresponding matter-plus-field charges on a hypersurface (\Sigma) are

\[
E[\Sigma]=\int_\Sigma n_\mu e^\mu\,d\Sigma,
\qquad
J_{\rm fields}[\Sigma]=\int_\Sigma n_\mu\ell^\mu\,d\Sigma.
\]

These integrals express local conservation of the non-gravitational sectors.
They are not yet the full ADM or Komar charges of a gravitating solution. The
metric itself carries the gravitational contribution, and the precise global
definition requires asymptotic conditions or an appropriate quasi-local or
covariant-phase-space construction.

#### 15.16.2 Why angular velocity cannot be made local for free

For a constant (\Omega), the linear combination

\[
k^\mu=\xi^\mu+\Omega\psi^\mu
\]

is again Killing, and its current gives the charge combination

\[
E-\Omega J.
\]

This is the stationary rotating generator used at a horizon when \(k\) becomes
the horizon generator and (\Omega) takes the horizon value. Receipt 193 does
not assume that such a horizon exists or determine (\Omega_H).

If one instead writes (\nabla_\mu\Omega\ne0), the product rule adds

\[
\boxed{
(T^\mu{}_{\nu}\psi^\nu)\nabla_\mu\Omega
=\ell^\mu\nabla_\mu\Omega
}
\]

to the divergence. A spacetime-dependent angular velocity is therefore not
silently compatible with the Killing-current proof. It needs its own dynamics
and stress exchange. This is the rotational analogue of the external-\(u(x)\)
obstruction in Receipt 191.

#### 15.16.3 Complex time and chemical potentials

Once the conserved generators have been obtained, the stationary
grand-canonical combination is

\[
\boxed{G=H-\Omega J-\Phi_Q Q.}
\]

Here (\Omega) is the rotational chemical potential and (\Phi_Q) is the
electric potential conjugate to the Maxwell charge. Analytic continuation of
the already defined real-time evolution,

\[
t=-i\beta,
\qquad
e^{-itG}\longmapsto e^{-\beta G},
\]

gives the thermal weight

\[
\boxed{
e^{-\beta(H-\Omega J-\Phi_QQ)}.
}
\]

This is a precise role for complex time and chemical potentials, but its order
of logic matters. Analytic continuation reorganizes generators that already
exist. It does not create \(H\), \(J\), or \(Q\), prove that the spacetime is
stationary, determine (\beta,\Omega,\Phi_Q), or supply a black-hole horizon.
Nor does it identify the thermal inverse temperature (\beta) with the graph
flow parameter, the golden depth, or any other thesis clock.

#### 15.16.4 What Receipt 193 proves and what it leaves open

The receipt uses a generic symmetric (4\times4) stress tensor and a generic
antisymmetric Killing derivative. Their complete contraction vanishes exactly.
Two negative controls retain a nonsymmetric stress and a non-Killing symmetric
derivative and show that the cancellation then fails. The stress-divergence
residual remains a nonzero polynomial until it is set to zero. A separate
negative control shows the additional source generated by
(\nabla_\mu\Omega\ne0). Finally, exact quadratic-field arithmetic verifies that
(t=-i\beta) changes (-itG) into (-\beta G) while preserving the separate
coefficients of (H,J,Q).

All 12 exact checks pass, and the saved JSON records the source hash. The
status boundary is:

- **Theorem:** a symmetric conserved stress tensor and a Killing field give a
  conserved current; constant linear combinations of Killing fields remain
  Killing.
- **Computation:** the four-dimensional symmetry contraction, off-shell
  residual, negative controls, and complex-time exponent identity.
- **Identification:** reading the axial charge as the rotational contribution
  needed by the packing load.
- **Open:** solving the coupled action for a stationary axisymmetric geometry;
  defining and matching the full gravitational boundary charges; showing that
  the solution is Kerr--Newman; deriving (\Omega_H,\Phi_H,\beta_H); and deriving
  the packing potential and coupling from the finite lattice.

The result now supplies conserved electromagnetic and rotational charges in
the circumstances where they mathematically exist. It still does not justify
the local constitutive identification

\[
u(x)=\left(\frac{J}{M^2}\right)^2+
\left(\frac{Q}{M}\right)^2,
\]

because the right-hand side contains global charges and no \(x\)-dependence.
The next test must therefore be a stationary axisymmetric reduction of the
actual coupled field equations, followed by a comparison of its asymptotic
charges and horizon discriminant with Kerr--Newman. If that reduction fails,
the phase model is not a Kerr--Newman completion even though its local
conservation laws are consistent.

### 15.17 The perfect square changes the scalar field equation

The conservation result in Receipt 192 used a canonical second-order scalar
sector. That sector cannot simply be renamed the interacting four-derivative
scalar of the perfect-square theory. If the conformal scalar is required to
remain on the perfect-square trajectory, its bare Lagrangian must instead
contain

\[
\boxed{
\mathcal L_{\rm PS}
=-\frac12X^2,
\qquad
X=\Box\sigma+\lambda(\nabla\sigma)^2.
}
\]

Expanding the square gives

\[
\mathcal L_{\rm PS}
=-\frac12(\Box\sigma)^2
-\lambda(\Box\sigma)(\nabla\sigma)^2
-\frac{\lambda^2}{2}\bigl((\nabla\sigma)^2\bigr)^2.
\]

Writing these three coefficients as (A,B,C), respectively, gives the exact
rank-one condition

\[
\boxed{B^2=4AC.}
\]

This is the relevant perfect-square requirement. It is not the statement that
an integer happens to be a square, that a Krein signature product is a square,
or that the free kinetic operator is denoted (H^2). Those other square
statements may be exact in their own settings, but none fixes the relative
interacting coefficients above.

The continuum field redefinition

\[
\Omega=e^{\lambda\sigma}
\]

obeys the exact chain rule

\[
\frac{\Box\Omega}{\lambda\Omega}
=\Box\sigma+\lambda(\nabla\sigma)^2=X.
\]

Thus the square can also be written as

\[
\mathcal L_{\rm PS}
=-\frac{1}{2\lambda^2}
\left(\frac{\Box\Omega}{\Omega}\right)^2.
\]

This identity explains why the conformal-factor formulation is relevant. It
still does not prove quantum stability. The renormalized Ward relations

\[
Z_3Z_\sigma^{1/2}=1,
\qquad
Z_4Z_\sigma=1
\]

imply \(Z_3^2=Z_4\), the same one-dimensional coupling locus. Showing that
loop corrections obey these relations requires the parent gravitational Ward
identity. The bare algebra alone does not supply that proof.

#### 15.17.1 Auxiliary form and independently varied equations

The fourth-order theory can be put into a first-derivative form without
discarding any equation. Introduce an independent auxiliary scalar \(f\) and set

\[
\mathcal L_{\rm aux}
=fX+\frac12f^2.
\]

The \(f\) equation is

\[
\boxed{E_f=f+X=0,}
\]

so \(f=-X\), and substitution gives \(\mathcal L_{\rm aux}=-X^2/2\)
exactly. Integrating the \(f\Box\sigma\) term by parts gives

\[
\mathcal L_{\rm aux}
=-\nabla_\mu f\nabla^\mu\sigma
+\lambda f(\nabla\sigma)^2+\frac12f^2
\]

up to a boundary term. This form makes the variational and stress calculation
explicit.

Keep the other packing variables \(\Phi^b\) as independent fields and add the
same arbitrary electromagnetic coupling used in Receipt 192. The completed
action is

\[
\boxed{
\begin{aligned}
S=\int d^4x\sqrt{-g}\Bigg[
&\frac{R-2\Lambda}{2\kappa}
-\nabla_\mu f\nabla^\mu\sigma
+\lambda f(\nabla\sigma)^2+\frac12f^2\\
&-\frac12\sum_bK_b(\nabla\Phi^b)^2
-W(\sigma,\Phi)
-\frac14Z(\sigma,\Phi)F^2
+\lambda_p C(p)
\Bigg]+S_\chi.
\end{aligned}}
\]

The auxiliary and conformal-scalar equations are

\[
\boxed{
\begin{aligned}
E_f={}&f+\Box\sigma+\lambda(\nabla\sigma)^2=0,\\
E_\sigma={}&
\Box f-2\lambda\nabla_\mu(f\nabla^\mu\sigma)
-W_{,\sigma}-\frac14Z_{,\sigma}F^2=0.
\end{aligned}}
\]

Eliminating \(f=-X\) gives the fourth-order equation

\[
\boxed{
-\Box X
+2\lambda\nabla_\mu(X\nabla^\mu\sigma)
-W_{,\sigma}-\frac14Z_{,\sigma}F^2=0.
}
\]

This replaces the canonical equation
\(K_\sigma\Box\sigma-W_{,\sigma}=0\). The other packing fields retain their
own equations. In particular, the perfect-square requirement does not justify
turning every phase fraction or the load variable into the conformal scalar.

#### 15.17.2 Stress identity and Maxwell exchange

For the integrated auxiliary Lagrangian, direct metric variation gives

\[
\begin{aligned}
T^{\rm PS}_{\mu\nu}={}&
\nabla_\mu f\nabla_\nu\sigma
+\nabla_\nu f\nabla_\mu\sigma
-2\lambda f\nabla_\mu\sigma\nabla_\nu\sigma\\
&+g_{\mu\nu}\left[
-\nabla_\rho f\nabla^\rho\sigma
+\lambda f(\nabla\sigma)^2+\frac12f^2-W
\right].
\end{aligned}
\]

Before any equation is imposed, it obeys

\[
\boxed{
\nabla^\mu T^{\rm PS}_{\mu\nu}
=E_\sigma^{(0)}\nabla_\nu\sigma+E_f\nabla_\nu f,
}
\]

where \(E_\sigma^{(0)}\) omits the Maxwell derivative
\(-Z_{,\sigma}F^2/4\). Including that term and the corresponding terms from
the other varied scalars gives

\[
\nabla^\mu T^{\rm scalars}_{\mu\nu}
=E_\sigma\nabla_\nu\sigma+E_f\nabla_\nu f
+\sum_bE_b\nabla_\nu\Phi^b
+\frac14F^2\nabla_\nu Z.
\]

The Maxwell identity remains

\[
\nabla^\mu T^{\rm EM}_{\mu\nu}
=F_{\nu\rho}(J^\rho+E_A^\rho)
-\frac14F^2\nabla_\nu Z.
\]

Adding charged matter therefore gives the complete off-shell statement

\[
\boxed{
\begin{aligned}
\nabla^\mu T^{\rm total}_{\mu\nu}
={}&F_{\nu\rho}E_A^\rho
+E_\sigma\nabla_\nu\sigma
+E_f\nabla_\nu f\\
&+\sum_bE_b\nabla_\nu\Phi^b+R_{\chi,\nu}.
\end{aligned}}
\]

Every residual remains visible. Total conservation follows only when the
Maxwell, perfect-square scalar, auxiliary, remaining scalar, and matter
equations are separately imposed. The electromagnetic exchange cancels for an
arbitrary differentiable function \(Z\); no horizon condition is encoded in
that cancellation.

#### 15.17.3 Finite square and its exact obstruction

The existing finite candidate has precisely the required polynomial degree:

\[
\boxed{
S_B[\sigma]
=\frac12\left\|
H\sigma-\lambda\Gamma_H(\sigma,\sigma)
\right\|_G^2.
}
\]

Its quadratic, cubic, and quartic coefficients automatically satisfy the same
rank-one relation \(B^2=4AC\). This is the correct finite bare candidate.

However, the literal finite transcription of the continuum field redefinition,

\[
\frac{e^{-\lambda\sigma_i}
(He^{\lambda\sigma})_i}{\lambda},
\]

does not truncate after the quadratic difference term. On a nontrivial edge
with field difference \(d\),

\[
\frac{1-e^{\lambda d}}{\lambda}
=-d-\frac{\lambda d^2}{2}
-\frac{\lambda^2d^3}{6}-\cdots.
\]

The \(-d^3/6\) coefficient is exactly nonzero. This is the obstruction already
isolated in Receipt 168: ordinary pointwise multiplication on the finite graph
does not obey the continuum exponential chain rule. The auxiliary finite
square is therefore a separately specified action, not the exponential action
with unwanted terms silently deleted.

Receipt 194 checks the coefficient relation, the renormalization-locus
implication, auxiliary elimination, continuum chain rule, all four components
of the auxiliary stress-divergence identity from independent jets, explicit
off-shell residuals, Maxwell exchange, the finite square, and the nonzero
higher-edge term. All 20 exact checks pass, and the JSON source hash matches.

The status boundary is:

- **Theorem for the stated bare action:** the perfect-square coefficient
  relation, auxiliary equivalence, stress identity, and on-shell
  Maxwell/Bianchi closure.
- **Computation:** all four \(3+1\) stress components and the finite-edge
  negative control.
- **Identification:** assigning \(\sigma\) to the gravitational conformal mode
  of the packing model and \(S_B\) to its finite regulator.
- **Open:** proving the renormalized Ward identity for the coupled theory,
  deriving the action from \(E_8\), Brandt data or Ricci flow, taking a
  controlled Lorentzian continuum limit, identifying \(\sigma\) with the load
  \(u\), and finding a Kerr--Newman solution.

#### 15.17.4 Actual level-167 vertices and the protection obstruction

The finite square can be resolved into its actual interaction vertices rather
than judged only by polynomial degree. Use the column-function convention

\[
B=B_2(167),\qquad H=3I-B,\qquad
G=\operatorname{diag}(1/w_i),\qquad GH=H^{\mathsf T}G,
\]

where the \(w_i\) are the monodromy weights. For pointwise multiplication,

\[
\Gamma_H(f,g)
=\frac12\{fHg+gHf-H(fg)\},\qquad
\Gamma_H(f,g)_i
=\frac12\sum_jB_{ij}(f_i-f_j)(g_i-g_j).
\]

Define

\[
E_\lambda(\sigma)=H\sigma-\lambda\Gamma_H(\sigma,\sigma)
\]

and introduce an independent auxiliary field \(F\):

\[
S_1[\sigma,F]
=\langle F,E_\lambda(\sigma)\rangle_G
-\frac12\langle F,F\rangle_G.
\]

Its algebraic equation is \(F=E_\lambda(\sigma)\). Stationary elimination,
not deletion of higher interactions, gives

\[
\begin{aligned}
S_B[\sigma]
&=\frac12\|E_\lambda(\sigma)\|_G^2\\
&=\frac12\langle H\sigma,H\sigma\rangle_G
-\lambda\langle H\sigma,\Gamma_H(\sigma,\sigma)\rangle_G\\
&\quad+\frac{\lambda^2}{2}
\langle\Gamma_H(\sigma,\sigma),
\Gamma_H(\sigma,\sigma)\rangle_G.
\end{aligned}
\]

This is exactly quadratic plus cubic plus quartic in \(\sigma\) at finite size.
There is a necessary contour qualification. Completing the square gives

\[
S_1=\frac12\|E_\lambda\|_G^2-\frac12\|F-E_\lambda\|_G^2,
\]

so the real-\(F\) Euclidean integral of \(e^{-S_1}\) diverges. The stationary
equation remains valid, but it is not a convergent real Gaussian integration.
A separately chosen imaginary contour \(F=i\eta\), with real \(\eta\), gives

\[
\int_{\mathbb R^{15}}d\eta\,
e^{-\frac12\eta^{\mathsf T}G\eta-i\eta^{\mathsf T}GE_\lambda}
=\frac{(2\pi)^{15/2}}{\sqrt{\det G}}
e^{-\frac12E_\lambda^{\mathsf T}GE_\lambda}.
\]

This supplies a convergent representation of the bosonic Euclidean weight,
not a Lorentzian contour, unitarity statement or ghost-measure construction.

The difference from the literal exponential transcription is already visible
at the first interacting orders. For the coordinate indicator \(\sigma=e_0\),
exact rational evaluation gives

\[
S_B(e_0)=\frac32-\frac12\lambda+\frac38\lambda^2.
\]

Squaring \(e^{-\lambda\sigma}He^{\lambda\sigma}/\lambda\) in the same metric
instead gives

\[
\frac32-\frac12\lambda+\frac78\lambda^2
-\frac18\lambda^3+\frac{31}{240}\lambda^4
-\frac1{80}\lambda^5+\frac{127}{13440}\lambda^6+\cdots.
\]

Thus the exponential construction changes the quartic field coefficient from
\(3/8\) to \(7/8\) and introduces a nonzero quintic coefficient \(-1/8\).
The polynomial square is a different specified response, not a truncation of
the exponential response.

Let \(\{\psi_a\}\) be a \(G\)-orthonormal eigenbasis,
\(H\psi_a=\mu_a\psi_a\), and define

\[
C_{abc}=\langle\psi_a,\psi_b\psi_c\rangle_G,\qquad
T_{abc}=\langle\psi_a,\Gamma_H(\psi_b,\psi_c)\rangle_G.
\]

Weighted self-adjointness and the product rule imply

\[
T_{abc}=\frac12(\mu_b+\mu_c-\mu_a)C_{abc}.
\]

The fully differentiated cubic vertex is

\[
\boxed{
V^{(3)}_{abc}
=-2\lambda A(\mu_a,\mu_b,\mu_c)C_{abc},
}
\]

where

\[
A(x,y,z)=xy+xz+yz-\frac12(x^2+y^2+z^2).
\]

For

\[
W_{ab,cd}=\langle
\Gamma_H(\psi_a,\psi_b),\Gamma_H(\psi_c,\psi_d)
\rangle_G,
\]

the quartic vertex is

\[
\boxed{
V^{(4)}_{abcd}
=4\lambda^2(W_{ab,cd}+W_{ac,bd}+W_{ad,bc}).
}
\]

The constant vector is the zero mode of \(H\), and
\(\Gamma_H(\mathbf1,f)=0\). Consequently every cubic or quartic vertex with a
constant external leg vanishes. The audit verifies the product identity on all
225 coordinate-basis pairs. In a numerical \(G\)-orthonormal spectral basis,
it verifies the cubic formula on all \(15^3\) triples with maximum residual
\(1.996\times10^{-14}\); the largest constant-leg cubic residual is
\(2.110\times10^{-15}\), and the largest constant-leg quartic residual is
\(5.421\times10^{-15}\).

This constant-mode selection rule is not yet the required momentum-space soft
theorem. On a translation-invariant lattice, products of Fourier modes obey
momentum conservation. If

\[
x=p^2,\qquad y=q^2,\qquad z=(p+q)^2,
\]

then

\[
A(x,y,z)=2\{p^2q^2-(p\cdot q)^2\}\ge0.
\]

The finite Brandt graph has no translation group supplying that multiplication
law. Indeed, \(\psi_1^2\) has thirteen spectral components above \(10^{-8}\),
not one product-momentum channel. More decisively, the coupled triple
\((a,b,c)=(2,2,10)\) has

\[
(\mu_2,\mu_2,\mu_{10})
=(0.588400666219,0.588400666219,4.18928746449),
\]

\[
A=-3.84510565989,\qquad
C=0.0353463495671,\qquad
V^{(3)}=0.271820897554
\quad(\lambda=1).
\]

Since \(A<0\), this coupled spectral triple cannot be the Euclidean
conserved-momentum Gram determinant above. The fixed fifteen-state graph is
also gapped away from its constant mode, so it contains no nontrivial sequence
of soft momenta approaching zero.

The separate periodic FCC limit succeeds in the qualified sense in which the
Brandt graph fails. For the twelve face-diagonal directions
\(d=(\pm1,\pm1,0)\) and permutations, set

\[
h_a(p)=\frac1{4a^2}\sum_d[1-\cos(a p\cdot d)].
\]

The exact moments are

\[
\sum_ddd^{\mathsf T}=8I,
\]

\[
\sum_d(p\cdot d)^4
=8\sum_i p_i^4+24\sum_{i<j}p_i^2p_j^2.
\]

Therefore

\[
h_a(p)
=p^2-\frac{a^2}{96}\sum_d(p\cdot d)^4+O(a^4),
\]

while the lattice product rule gives

\[
\gamma_a(p,q)
=\frac12\{h_a(p)+h_a(q)-h_a(p+q)\}.
\]

At fixed physical momenta the cubic kinematic factor tends to the Gram
numerator with controlled \(O(a^2)\) artifacts. Inversion symmetry suppresses
the leading odd neighbour moment, so the unwanted exponential-response terms
are \(O(a^2)\) in this smooth continuum limit even though they are nonzero at
every fixed lattice spacing. This is a controlled spatial FCC limit, not an
exact finite truncation.

A formal cohomological completion can be written with

\[
Q\sigma=c,\qquad Qc=0,\qquad
Q\bar c=F,\qquad QF=0,\qquad Q^2=0,
\]

and

\[
S_{\rm coh}
=Q\left\langle\bar c,
E_\lambda(\sigma)-\frac12F\right\rangle_G.
\]

Its ghost operator is the Fréchet derivative

\[
J_E[\sigma]\eta
=H\eta-2\lambda\Gamma_H(\sigma,\eta).
\]

It obeys \(J_E[\sigma]\mathbf1=0\), so the global shift mode must be fixed or
quotiented before its determinant is formed. This Jacobian is not the Chapter
10 hopping operator \(I-uB\). Nilpotence protects the relation between a chosen
response, its square and its Jacobian, but does not select
\(E_\lambda=H\sigma-\lambda\Gamma_H(\sigma,\sigma)\) from the larger class of
constant-shift-invariant edge responses. In particular, it permits deformations
containing the higher difference moments seen in the exponential audit.

The resulting status is:

- **Theorem/exact computation:** the auxiliary stationary equation, polynomial
  square, rational indicator coefficients, product rule, constant-mode
  decoupling and FCC moment identities.
- **Numerical spectral computation:** all \(15^3\) vertex checks, the thirteen-
  channel product spread, the incompatible coupled triple and the stated
  residual bounds.
- **Candidate:** the polynomial \(E_\lambda\) as a finite regulator of the
  interacting square.
- **Open:** a symmetry selecting that response and protecting its relative
  coefficients in the effective measure; a four-dimensional time-like lattice
  direction, Lorentzian contour and causal prescription; a momentum-compatible
  map between the Brandt and periodic sectors; and the gravitational Ward
  identity.

The canonical
[finite auxiliary-square report](notes/Turok%20Correspondance/notebooks/finite_auxiliary_square_vertex_audit.md)
and its
[Sage audit](notes/Turok%20Correspondance/notebooks/finite_auxiliary_square_vertex_audit.sage)
retain the complete derivation and printed spectral data. The canonical rerun
ends with ALL ASSERTIONS PASSED.

### 15.18 The \(E_8\) exponential generator has a controlled perfect-square limit

Receipt 194 left a sharp apparent conflict. The finite polynomial response

\[
H\sigma-\lambda\Gamma_H(\sigma,\sigma)
\]

has exactly the desired quadratic, cubic and quartic square, whereas the
literal exponential response contains every higher field difference. Receipt
168 correctly showed that those higher terms do not vanish on a fixed finite
graph. The next question is not whether that negative result can be discarded;
it cannot. The right question is whether the extra terms have a controlled
lattice-spacing limit.

Receipt 195 answers that question for one sharply specified object: the
translation-invariant nearest-neighbour stencil of the \(E_8\) lattice. This
must be distinguished from two other objects already used in the thesis:

1. the graph whose 240 vertices are the roots of \(E_8\), with adjacency
   defined by a root inner product; and
2. the fifteen-state Brandt graph at level 167.

The calculation below concerns neither finite graph. Its 240 roots are jump
**directions** from each point of the infinite \(E_8\) lattice. Relating this
translation stencil to either finite quotient remains a separate problem.

#### 15.18.1 Exact moments of the 240 jump directions

Let \(\mathcal R\) be the 240 minimal roots of \(E_8\), normalized by
\(|r|^2=2\). The receipt constructs them exactly as the 112 roots
\((\pm1,\pm1,0^6)\) and the 128 even-parity half-sign roots. It verifies

\[
r\in\mathcal R\quad\Longrightarrow\quad-r\in\mathcal R.
\]

Thus the stencil is centrally symmetric. Exact rational summation gives the
second-moment tensor

\[
\boxed{
\sum_{r\in\mathcal R}r_i r_j=60\,\delta_{ij}.
}
\]

The coefficient 60 fixes the continuum normalization below; it is not fitted
to the desired Laplacian. The full fourth-moment tensor is

\[
\boxed{
\sum_{r\in\mathcal R}r_i r_jr_kr_\ell
=12\left(
\delta_{ij}\delta_{k\ell}
+\delta_{ik}\delta_{j\ell}
+\delta_{i\ell}\delta_{jk}
\right).
}
\]

Two contractions used later are therefore

\[
\sum_r(r\mathbin{\cdot}v)^4=36|v|^4
\]

and, for any symmetric matrix \(A\),

\[
\sum_r(r\mathbin{\cdot}v)^2(r^{\mathsf T}Ar)
=12\left(|v|^2\operatorname{tr}A+2v^{\mathsf T}Av\right).
\]

These are polynomial identities for arbitrary \(v\) and \(A\), not numerical
checks at a chosen field configuration.

#### 15.18.2 The normalized lattice operator

For lattice spacing \(a>0\), define the positive graph Laplacian

\[
\boxed{
(H_af)(x)=\frac{1}{30a^2}
\sum_{r\in\mathcal R}\bigl[f(x)-f(x+ar)\bigr].
}
\]

Taylor expansion followed by the exact second-moment identity gives

\[
H_af=-\Delta f+O(a^2).
\]

The factor \(30\) is forced because the Taylor coefficient is
\(\tfrac12\sum_r r_i r_j=30\delta_{ij}\). With the sign convention used for
the positive finite graph Laplacian, the limit is \(-\Delta\), not \(+\Delta\).

Define its carré du champ by the same product-rule convention used for the
Brandt operator:

\[
\begin{aligned}
\Gamma_a(f,g)
&=\frac12\left(fH_ag+gH_af-H_a(fg)\right)\\
&=\frac{1}{60a^2}\sum_{r\in\mathcal R}
\bigl[f(x+ar)-f(x)\bigr]
\bigl[g(x+ar)-g(x)\bigr].
\end{aligned}
\]

The same second moment gives

\[
\Gamma_a(\sigma,\sigma)=|\nabla\sigma|^2+O(a^2).
\]

No continuum scalar equation has been inserted in either step. Both leading
operators follow from the root moments and Taylor's theorem.

#### 15.18.3 Exact exponential response at nonzero spacing

Now define the exact finite-spacing logarithmic response

\[
\boxed{
E_a(\sigma)
=\frac{e^{-\lambda\sigma}H_ae^{\lambda\sigma}}{\lambda}
=\frac{1}{30\lambda a^2}
\sum_{r\in\mathcal R}
\left[1-e^{\lambda\delta_r\sigma}\right],
}
\]

where

\[
\delta_r\sigma=\sigma(x+ar)-\sigma(x).
\]

Expanding only in the field difference gives the exact formal decomposition

\[
\boxed{
E_a(\sigma)
=H_a\sigma-\lambda\Gamma_a(\sigma,\sigma)+R_a(\sigma),
}
\]

with

\[
R_a
=-\frac{1}{30a^2}
\sum_{r\in\mathcal R}\sum_{n\ge3}
\frac{\lambda^{n-1}}{n!}(\delta_r\sigma)^n.
\]

This formula preserves the finite-graph obstruction. At fixed \(a\), the
remainder is generically nonzero. Central symmetry does not delete it.

What central symmetry does is pair the expansions at \(r\) and \(-r\). Every
complete stencil expression is then even in \(a\). The nominal \(O(a)\) term
after division by \(a^2\) cancels, as do all other odd powers of \(a\). The
first possible correction is therefore \(O(a^2)\).

#### 15.18.4 The leading remainder is fixed exactly

Let

\[
g=\nabla\sigma,
\qquad
A=\operatorname{Hess}\sigma.
\]

Along one root direction,

\[
\delta_r\sigma
=a(r\mathbin{\cdot}g)
+\frac{a^2}{2}(r^{\mathsf T}Ar)+O(a^3).
\]

The cubic field-difference term has

\[
(\delta_r\sigma)^3
=a^3(r\mathbin{\cdot}g)^3
+\frac{3a^4}{2}
(r\mathbin{\cdot}g)^2(r^{\mathsf T}Ar)+O(a^5).
\]

The \(a^3\) sum vanishes by \(r\leftrightarrow-r\). Contracting the surviving
term with the exact fourth moment gives

\[
\sum_r(\delta_r\sigma)^3
=18a^4\left(
|\nabla\sigma|^2\Delta\sigma
+2\operatorname{Hess}\sigma(\nabla\sigma,\nabla\sigma)
\right)+O(a^6).
\]

Similarly,

\[
\sum_r(\delta_r\sigma)^4
=36a^4|\nabla\sigma|^4+O(a^6).
\]

Substitution into the exact remainder yields

\[
\boxed{
\begin{aligned}
R_a(\sigma)=-a^2\Bigg\{
&\frac{\lambda^2}{10}
\left[
|\nabla\sigma|^2\Delta\sigma
+2\operatorname{Hess}\sigma(\nabla\sigma,\nabla\sigma)
\right]\\
&+\frac{\lambda^3}{20}|\nabla\sigma|^4
\Bigg\}+O(a^4).
\end{aligned}
}
\]

The coefficients \(1/10\) and \(1/20\) are forced by the 240-root moment
tensors and the exponential factorials. No free parameter is used to cancel
the remainder.

There is a useful negative control. For an affine field with unit gradient,
zero Hessian and \(\lambda=1\), the leading correction is

\[
R_a=-\frac{a^2}{20}+O(a^4),
\]

which is nonzero. The exact finite exponential therefore never becomes the
two-term response merely because the stencil is inversion symmetric.

#### 15.18.5 The local continuum theorem

For fixed \(\lambda\) and a sufficiently smooth field \(\sigma\), with the required derivatives
bounded on the neighborhood sampled by the stencil, the previous calculation
gives the local limit

\[
\boxed{
E_a(\sigma)
\longrightarrow
-\left[\Delta\sigma+\lambda|\nabla\sigma|^2\right]
\qquad(a\to0).
}
\]

On compact sets with the relevant derivatives through sixth order bounded,
the displayed remainder expansion is uniform with an \(O(a^4)\) term after
the explicit \(a^2\) correction. Squaring removes the overall sign:

\[
\boxed{
\frac12E_a(\sigma)^2
\longrightarrow
\frac12\left[
\Delta\sigma+\lambda|\nabla\sigma|^2
\right]^2.
}
\]

This is the requested bridge at the level actually proved: the exact
exponential response of the normalized eight-dimensional \(E_8\) translation
stencil converges locally to the Euclidean perfect-square response. The
polynomial finite action of Receipt 194 is its two-term truncation, and the
terms discarded by that truncation are now controlled as lattice artifacts
of order \(a^2\) for smooth fields.

This does not yet prove convergence of a global action. For that, the vertex
sum needs its cell-volume factor, a specified domain or compact quotient,
boundary conditions, a field-interpolation map, and a norm in which the
convergence is established. Nor does an eight-dimensional Euclidean local
limit itself produce a Lorentzian \(3+1\) spacetime. A projection must be
specified and its induced second and fourth moments recomputed; calling four
coordinates spacetime would not be a derivation.

#### 15.18.6 No-smuggling audit and next obstruction

Receipt 195 performs 18 exact checks. It enumerates all 240 roots over the
rationals, verifies central symmetry and norm two, checks all components of
the second- and fourth-moment tensors, fixes the normalization, derives the
two leading remainder coefficients, retains a nonzero finite-spacing control,
and checks that the response square has the desired continuum sign.

The status boundary is:

- **Theorem for the specified stencil:** the exact moment tensors, the
  finite exponential series, cancellation of odd spacing orders, the explicit
  \(a^2\) correction and the local smooth-field limit.
- **Computation:** exact rational enumeration of all 240 roots and all 4096
  fourth-moment components, plus the symbolic edge-series controls.
- **Identification:** treating this translation-invariant \(E_8\) stencil as
  the microscopic regulator of the thesis conformal scalar.
- **Open:** deriving the stencil or a quotient of it from the Brandt dynamics;
  specifying the physical lattice measure and spacing; proving global action
  convergence; constructing the \(8\to3+1\) Lorentzian projection; coupling
  the limit to the Ricci sector; proving the quantum Ward identity; and
  finding stationary charged rotating solutions.

The immediate next test is therefore no longer “do the higher differences
vanish?” They do not. It is whether the thesis projection or quotient carries
the exact \(E_8\) second- and fourth-moment structure into a \(3+1\) operator
without introducing an anisotropic tensor or a fitted normalization.

### 15.19 Both canonical projection maps preserve the required moments

Receipt 195 ended with a precise projection question. Receipt 196 now answers
the linear-algebra part using both exact (4\times8) maps stated in canonical
Chapter 4. The first is the explicit (R_\parallel) used in Receipts 15, 28
and 190 and produces two 120-root shells. The second is
([I_4\mid\varphi I_4]) and produces the five classes
(24+24+144+24+24). No new four-plane is selected to improve the answer.

The two maps are not the same map in different notation. Their normalized
rank-four projectors are unequal, and their row spaces together span the full
rank-eight $E_8$ parent coordinate space. Receipt 196 therefore tests both
rather than silently identifying them.

The result is clean: for either map, the complete multiset of all 240
projected root directions has exactly isotropic second and fourth moments.
After each projection's own conformal normalization, the coefficients are the
same 60 and 12 that appeared before projection. There is no residual
anisotropic tensor and no fitted normalization.

That statement concerns the complete projected direction multiset. It is not
yet a theorem about the point-dependent neighbour set of an acceptance-window
quasicrystal. This distinction is essential and is retained throughout the
calculation.

#### 15.19.1 The thesis matrix fixes its own normalization

Let (R_\parallel) be the thesis matrix

\[
R_\parallel=
\begin{pmatrix}
1&\varphi&0&-1&\varphi&0&0&0\\
\varphi&0&1&\varphi&0&-1&0&0\\
0&1&\varphi&0&-1&\varphi&0&0\\
0&0&0&0&0&0&\varphi^2&1/\varphi
\end{pmatrix},
\]

and let (R_\perp) be its Galois conjugate under
(\sqrt5\mapsto-\sqrt5). Exact calculation in
(\mathbb Q(\sqrt5)) gives

\[
\boxed{
R_\parallel R_\parallel^{\mathsf T}=(5+\sqrt5)I_4,
\qquad
R_\perp R_\perp^{\mathsf T}=(5-\sqrt5)I_4.
}
\]

The two row spaces are mutually orthogonal:

\[
R_\parallel R_\perp^{\mathsf T}=0.
\]

Consequently

\[
P_\parallel=
\frac{R_\parallel^{\mathsf T}R_\parallel}{5+\sqrt5},
\qquad
P_\perp=
\frac{R_\perp^{\mathsf T}R_\perp}{5-\sqrt5}
\]

are complementary rank-four orthogonal projectors. These are exactly the
projectors checked in Receipt 190.

Set

\[
c_+=5+\sqrt5,
\qquad
Q_\parallel=\frac{R_\parallel}{\sqrt{c_+}}.
\]

Then (Q_\parallel Q_\parallel^{\mathsf T}=I_4). Dividing by
(\sqrt{c_+}) is therefore not a fitted physical coefficient; it is the
unique normalization that turns the already specified conformal rows into an
isometric row map.

Canonical Chapter 4 also states the distinct five-shell map

\[
S_\parallel=[I_4\mid\varphi I_4],
\qquad
S_\perp=[I_4\mid\bar\varphi I_4].
\]

It obeys

\[
S_\parallel S_\parallel^{\mathsf T}
=\frac{5+\sqrt5}{2}I_4,
\qquad
S_\perp S_\perp^{\mathsf T}
=\frac{5-\sqrt5}{2}I_4,
\qquad
S_\parallel S_\perp^{\mathsf T}=0.
\]

Its normalized projectors are complementary, but its parallel projector is
not (P_\parallel). Thus “the two-shell projection” and “the five-shell
projection” are two distinct conformal four-planes in the displayed root
coordinates. Their physical relationship still requires an explicit lattice
isometry, window transformation or dynamical selection; equal moment tensors
alone do not make them equivalent.

#### 15.19.2 The full projected moment tensors

For every minimal (E_8) root (r), define the normalized two-shell projected
direction

\[
y(r)=Q_\parallel r.
\]

The second moment follows directly from the eight-dimensional identity:

\[
\begin{aligned}
\sum_{r\in\mathcal R}y(r)y(r)^{\mathsf T}
&=Q_\parallel
\left(\sum_r rr^{\mathsf T}\right)
Q_\parallel^{\mathsf T}\\
&=60Q_\parallel Q_\parallel^{\mathsf T}\\
&=\boxed{60I_4}.
\end{aligned}
\]

Receipt 196 also evaluates the components directly over
(\mathbb Q(\sqrt5)). Before normalization they are

\[
\sum_r(R_\parallel r)_\mu(R_\parallel r)_\nu
=60c_+\delta_{\mu\nu}.
\]

The normalized fourth moment is

\[
\boxed{
\sum_r y_\mu y_\nu y_\rho y_\sigma
=12\left(
\delta_{\mu\nu}\delta_{\rho\sigma}
+\delta_{\mu\rho}\delta_{\nu\sigma}
+\delta_{\mu\sigma}\delta_{\nu\rho}
\right).
}
\]

Equivalently, the unnormalized fourth moment has coefficient (12c_+^2).
Thus the projected multiset carries no rank-four anisotropic residual. Every
one of the (4^4=256) components agrees with the unique isotropic tensor.

The perpendicular projection behaves in the same way, with (c_+) replaced
by (c_-=5-\sqrt5). The parallel and perpendicular second moments are
separately isotropic, and their row spaces are exactly orthogonal. This proves
the moment statement on both sides of the fold rather than only on the chosen
parallel side.

Applying the same calculation to
(S_\parallel/\sqrt{(5+\sqrt5)/2}) gives exactly the same normalized full
moments, (60I_4) and the fourth-order coefficient 12. Therefore both
canonical projections pass the full-multiset continuum test even though their
row spaces and shell partitions differ.

#### 15.19.3 Each 120-root shell is isotropic separately

The 240 parallel images split into the two shells already found by Receipt
190:

\[
\begin{array}{c|c|c}
\text{shell}&\text{number of roots}&|R_\parallel r|^2\\ \hline
\text{inner}&120&4\\
\text{outer}&120&4\varphi^2.
\end{array}
\]

Receipt 196 finds, without floating-point binning,

\[
\sum_{r\in\mathcal R_{\rm in}}
(R_\parallel r)(R_\parallel r)^{\mathsf T}=120I_4,
\]

\[
\sum_{r\in\mathcal R_{\rm out}}
(R_\parallel r)(R_\parallel r)^{\mathsf T}
=120\varphi^2I_4.
\]

Their fourth-moment coefficients are respectively

\[
80,
\qquad
80\varphi^4.
\]

These shell tensors add exactly to the full projected tensors:

\[
120(1+\varphi^2)=60(5+\sqrt5),
\]

\[
80(1+\varphi^4)=12(5+\sqrt5)^2.
\]

Therefore neither shell is responsible for cancelling an anisotropy in the
other. Each 120-direction (H_4) shell is already second- and fourth-order
isotropic by itself. Selecting only one complete shell changes the scalar
normalization and the finite (a^2) coefficient, but it does not introduce an
anisotropic tensor.

The separate five-shell map is now geometrically checked rather than inferred
from the integer sum alone. Its exact squared radii and populations are

\[
\begin{array}{c|ccccc}
|S_\parallel r|^2
&\varphi^{-2}&2&\frac{5+\sqrt5}{2}&2\varphi^2&\varphi^4\\ \hline
\#
&24&24&144&24&24.
\end{array}
\]

Using the complementary (S_\perp) projection, exactly the central 144 roots
have equal normalized parallel and perpendicular squared norms. Receipt 196
also checks each of these five shells separately. If a shell has population
(N) and squared radius (\rho^2), its tensors are

\[
\sum_{r\in\text{shell}}yy^{\mathsf T}
=\frac{N\rho^2}{4}I_4,
\]

\[
\sum_{r\in\text{shell}}y_iy_jy_ky_\ell
=\frac{N\rho^4}{24}
(\delta_{ij}\delta_{k\ell}
+\delta_{ik}\delta_{j\ell}
+\delta_{i\ell}\delta_{jk}).
\]

All five anisotropic residuals vanish exactly. This supplies the geometric
calculation that the earlier Lean file did not: that file proves the arithmetic
sum of its declared list, whereas Receipt 196 constructs the projection and
checks the root classes themselves.

The central population also gives the exact twelve-chain

\[
24=2Z_A,
\qquad
144=Z_A^2=12^2=F_{12}.
\]

The nontrivial uniqueness statement is specifically \(F_{12}=12^2\): by
Cohn's square-Fibonacci theorem, there is no other positive \(n>1\) with
\(F_n=n^2\). The outer populations \(24\) are simply \(2\times12\), not
additional Fibonacci-square solutions.

Three occurrences of 144 must be distinguished. Receipt 196 has 144 central
projected roots. Chapter 9's harmonic truncation has
\(\sum_{\ell=0}^{11}(2\ell+1)=144\) modes, of which its stated \(O_h\)
boundary calculation blocks seven, leaving \(144-7=137\). Chapter 6 has
\(N_{B_6}=144\) closed non-backtracking six-walks. Separately, Ricci surgery
acts on the fifteen states of \(B_2(167)\) and removes three:

\[
\boxed{144-7=137,\qquad 15-3=12.}
\]

These are different operators on different spaces. Their integer agreement is
exact, but Receipt 196 does not construct an elementwise intertwiner between
central roots, harmonic modes and Brandt walks. In particular, the seven
harmonic/frustration modes are not the three states removed by Ricci flow.

#### 15.19.4 The three spatial rows also pass

The first three rows of (R_\parallel) are the thesis's (H_3\) spatial
subblock. Since the four rows have equal norm and are mutually orthogonal,
discarding the fourth row leaves

\[
\sum_r y_i y_j=60\delta_{ij},
\qquad i,j\in\{1,2,3\},
\]

after the same conformal normalization. The spatial fourth moment is likewise

\[
\sum_r y_i y_jy_ky_\ell
=12(\delta_{ij}\delta_{k\ell}
+\delta_{ik}\delta_{j\ell}
+\delta_{i\ell}\delta_{jk}).
\]

Thus the complete projected direction multiset has no preferred spatial axis
through fourth order. The second-order cross moment between any spatial row
and the fourth row vanishes. At fourth order the nonzero mixed moment is

\[
\sum_r y_i y_j y_4^2=12\delta_{ij},
\]

which is exactly the mixed contraction required by four-dimensional Euclidean
isotropy, not an anisotropic defect.

This is an exact spatial-isotropy result. It still does not make the fourth
coordinate time. With real projected coordinates, all four signs remain
Euclidean.

#### 15.19.5 Complex time supplies the Lorentzian tensor algebraically

The thesis already uses complex time, so the relevant continuation can be
tested rather than described verbally. Define

\[
W=\operatorname{diag}(1,1,1,i),
\qquad
z=Wy,
\qquad
\eta=\operatorname{diag}(1,1,1,-1).
\]

There are two products that must not be confused. With Hermitian conjugation,

\[
WW^\dagger=I_4,
\]

so (W) is unitary and does not change a positive Hermitian norm. With the
bilinear transpose used in analytic continuation,

\[
\boxed{WW^{\mathsf T}=\eta.}
\]

The continued second moment is therefore

\[
\boxed{
\sum_rz_\mu z_\nu=60\eta_{\mu\nu}.
}
\]

The fourth moment becomes

\[
\boxed{
\sum_rz_\mu z_\nu z_\rho z_\sigma
=12\left(
\eta_{\mu\nu}\eta_{\rho\sigma}
+\eta_{\mu\rho}\eta_{\nu\sigma}
+\eta_{\mu\sigma}\eta_{\nu\rho}
\right).
}
\]

Receipt 196 checks all these components exactly in
(\mathbb Q(\sqrt5,i)). Hence the complex-time continuation converts the
Euclidean moment tensors into the Lorentzian moment tensors with no leftover
anisotropy.

This is an algebraic Wick continuation. The continued jump directions are
complex, so the resulting operator is not a real positive Markov or graph
Laplacian. Nor has the fourth projected coordinate been dynamically selected
as time. Those are physical requirements beyond the tensor identity.

#### 15.19.6 Consequence for the perfect-square response

Using the normalized directions (y(r)), define

\[
(H_a^\parallel f)(x)
=\frac1{30a^2}\sum_r[f(x)-f(x+ay(r))].
\]

The exact projected moments give

\[
H_a^\parallel f\longrightarrow-\Delta_4f,
\qquad
\Gamma_a^\parallel(\sigma,\sigma)
\longrightarrow|\nabla_4\sigma|^2.
\]

The exponential response therefore satisfies

\[
E_a^\parallel
\longrightarrow
-(\Delta_4\sigma+\lambda|\nabla_4\sigma|^2).
\]

Because the normalized second- and fourth-moment coefficients remain 60 and
12, the leading remainder coefficients remain exactly those of Receipt 195:

\[
-\frac1{10}
\quad\text{for the cubic-difference contraction},
\qquad
-\frac1{20}
\quad\text{for the quartic-difference contraction}.
\]

Thus the full projected multiset preserves the local Euclidean
perfect-square bridge with no anisotropic correction. If the unnormalized
thesis coordinates (R_\parallel r) are retained, the Laplacian normalization
is forced to (1/(30c_+a^2)), and the first lattice-artifact coefficients are
(-c_+/10) and (-c_+/20). This is precisely the rescaling expected from
jump lengths enlarged by (sqrt{c_+}); it is not an adjustable mismatch.

After the specified bilinear complex-time continuation, the formal local
limit becomes

\[
-\left[
\Box_\eta\sigma
+\lambda\eta^{\mu\nu}
\partial_\mu\sigma\partial_\nu\sigma
\right],
\]

and its square has the Lorentzian perfect-square form used in Receipt 194.
The word “formal” here records the missing dynamical and analytic-continuation
input, not a failure of the moment calculation.

#### 15.19.7 What remains after the successful tensor test

Receipt 196 passes 44 exact checks. It uses the canonical Sage (E_8) roots,
both exact thesis projections, and exact number fields throughout. It checks
the conformal factors, complementary projectors, distinction of the two row
spaces, 240 distinct projected roots under each map, both complete moment
tensors, all seven shell moment tensors, the five-shell central symmetric
class, the three-row spatial tensors, the spatial/fourth-coordinate mixed
moments, the complex-time Lorentzian tensors, and both response coefficients.

The result closes the question posed at the end of Receipt 195 for the
**complete linear projected multisets**:

\[
\boxed{
\text{Both canonical projection maps preserve second- and fourth-order
isotropy exactly.}
}
\]

The remaining obstruction has moved to the cut-and-project dynamics. A real
Elser--Sloane quasicrystal is selected by an internal acceptance window. At a
physical point with internal coordinate (x_\perp), the accepted local jumps
would have the form

\[
\mathcal R_W(x_\perp)
=\{r\in\mathcal R:
x_\perp+aR_\perp r\in W\}.
\]

This subset can vary with (x_\perp) and need not contain all 240 directions
or a complete 120-root shell. Its local tensors

\[
M^{(2)}_{\mu\nu}(x_\perp)
=\sum_{r\in\mathcal R_W(x_\perp)}y_\mu(r)y_\nu(r)
\]

and (M^{(4)}(x_\perp)) may therefore be anisotropic. The current thesis
specifies the parallel/perpendicular spaces and the shell geometry, but it
does not give an explicit acceptance region and neighbour rule sufficient to
compute these local tensors. No window was invented in Receipt 196.

The status boundary is:

- **Theorem/computation:** exact preservation of second- and fourth-order
  isotropy by both canonical linear projection maps; their distinct row
  spaces; both shell decompositions and their separate isotropy;
  spatial-subblock isotropy; exact Lorentzian moment tensors after the stated
  bilinear complex-time continuation.
- **Identification:** treating the complete 240 projected directions as the
  physical local stencil and treating the fourth projected coordinate as the
  coordinate analytically continued to time.
- **Open:** specifying and testing the acceptance window; deriving a global
  quasicrystal action and measure; selecting the time direction dynamically;
  relating the projected stencil to the Brandt graph; coupling it to the Ricci
  flow and Maxwell sectors; proving the quantum Ward identity; and finding a
  Kerr--Newman solution.

The next non-smuggled calculation requires the actual window (W), or the
weighting function that replaces it in the symmetric cut-and-project
construction. Without that object there is no well-defined physical local
neighbour set to test.

### 15.20 Miller planes, the $[111]$ zone and the transverse $A_2$ sheet

The word “plane” was being used for two different objects in the earlier
narrative. Receipt 197 separates them before any physical interpretation is
made. For a direct lattice with fractional coordinates $(x,y,z)$, the family
$(hkl)$ is

\[
hx+ky+lz=C,
\]

with reciprocal-lattice normal

\[
\mathbf g_{hkl}=h\mathbf a^*+k\mathbf b^*+l\mathbf c^*.
\]

The braces $\{hkl\}$ denote all symmetry-equivalent plane orientations, whereas
$[uvw]$ denotes a direct-lattice direction. In a cubic lattice only, the normal
to $(hkl)$ is parallel to the direction $[hkl]$. A direction $[uvw]$ belongs
to the zone of $(hkl)$ when

\[
hu+kv+lw=0.
\]

For the $[111]$ zone this becomes $h+k+l=0$. Choosing the lowest-index
$\{110\}$ family gives three unoriented primitive representatives,

\[
(1\bar10),\qquad(01\bar1),\qquad(\bar101).
\]

Their reciprocal normals can be written

\[
n_1=(1,-1,0),\qquad
n_2=(0,1,-1),\qquad
n_3=(-1,0,1).
\]

Every one is transverse to the zone axis:

\[
n_i\cdot(1,1,1)=0.
\]

They also obey

\[
n_1+n_2+n_3=0,
\qquad
n_i\cdot n_i=2,
\qquad
n_i\cdot n_j=-1\quad(i\ne j).
\]

Therefore the three oriented normals meet pairwise at $120°$. Including their
negatives gives six norm-two vectors spanning a two-dimensional subspace. This
is exactly the $A_2$ root system in the plane transverse to $[111]$. The rank-two
sheet is consequently a literal crystallographic construction at this level;
it is not obtained by renaming a rank-three cell.

There is a distinct direction construction. Set

\[
d_1=[110],\qquad d_2=[101],\qquad d_3=[011].
\]

These are face-diagonal directions, not Miller planes. They satisfy

\[
d_i\cdot d_i=2,
\qquad
d_i\cdot d_j=1\quad(i\ne j),
\qquad
d_1+d_2+d_3=2[111].
\]

Thus they are pairwise at $60°$ in the cubic three-space and are not themselves
transverse to $[111]$. Let

\[
P_{111}^{\perp}
=I-\frac{aa^{\mathsf T}}{a\cdot a},
\qquad a=(1,1,1).
\]

For $p_i=P_{111}^{\perp}d_i$, exact rational calculation gives

\[
p_1+p_2+p_3=0,
\qquad
p_i\cdot p_i=\frac23,
\qquad
p_i\cdot p_j=-\frac13\quad(i\ne j).
\]

The projected face diagonals therefore form the same $120°$ transverse triple.
This reconciles the earlier $60°$ and $120°$ statements: the former is the angle
between unprojected direct-lattice directions; the latter is the angle between
their images in $(111)$, and also between the chosen oriented zone-plane normals.

Receipt
[`197_miller_plane_zone_axis_a2.sage`](04_substrate/sage/197_miller_plane_zone_axis_a2.sage)
checks sixteen exact statements over $\mathbb Q$ and saves the complete record in
[`197_miller_plane_zone_axis_a2.json`](04_substrate/sage/_out/197_miller_plane_zone_axis_a2.json).
No color state, Kerr variable, graph vertex or fitted coefficient appears in the
calculation.

The no-smuggling boundary is therefore sharp:

- **Theorem/computation:** Miller notation, the cubic zone law, the three chosen
  primitive $\{110\}$-type orientations, their rank-two six-root $A_2$ system,
  and the $60°\to120°$ projection identities.
- **Choice:** selecting the lowest-index $\{110\}$ family among the infinitely many
  plane families in the $[111]$ zone.
- **Identification:** naming the selected orientations color channels and matching
  them to three equal Kerr rotation planes or three Fano lines.
- **Open:** an explicit equivariant map from the embedded Brandt/cuboctahedral
  $(4,4,4)$ graph classes to these crystallographic planes, followed by a dynamical
  derivation of the color action.

The correction also removes an invalid argument from Chapter 8. Three planes that
all contain $[111]$ intersect pairwise along that common zone axis, not along three
different cubic axes. Hence the six off-diagonal Gell-Mann matrices come from the
three unordered channel pairs with symmetric and antisymmetric matrix units. The
$6+2=8$ count is exact after a complex three-channel color space is supplied, but it
is not derived from three distinct crystallographic intersection axes.
