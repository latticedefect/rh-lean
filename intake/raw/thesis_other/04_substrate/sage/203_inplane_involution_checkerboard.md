# IC-01 — An internal involution in each fixed triangular cell

Exploratory test of Tom Blackburn's clarified proposal, 2026-09-09.

The triangle is the cell frame. The circular object inside it represents the
projected/internal black-hole state. Three projected axis directions reach the
triangle's vertices. The triangular frames remain locked in the sheet while the
internal configuration involutes in the plane. Adjacent triangular cells carry
the proposed alternating signs. The circle is not the triangle's boundary, and
the calculation does not rotate the tiles.

![Six triangular cells with alternating internal configurations](203_inplane_involution_checkerboard.svg)

## Outcome

**The specified internal model is consistent and has a conditional locking
energy.** A noncentral phase-dressed involution exists on a two-dimensional
internal circle. The triangular-cell neighbour graph admits the checkerboard
without frustration. The existing two-channel bond action, with specified
opposite-frame transporters, reduces exactly to

\[
E_{ij}=2\kappa\sin^2(\theta_j-\theta_i).
\]

The synchronized checkerboard minimizes this bond energy. Small relative-phase
disturbances have a positive quadratic energy; a wrong-sign cell costs
\(6\kappa\) when its three neighbours, their phases and the links are held fixed.

These statements are **computation-grade for the specified model**. The key
physical conditions are not hidden: the moving mirror must be noncentral, the
transport links must be physically constrained, and an evolution law must be
supplied. None of these tests derives an eight-dimensional Kerr/Myers–Perry
involution, a collapse singularity or a gravitational clock normalization.
The local golden spectrum also need not disappear.

## 1. The correct involution, not an assumed rotation

The letter introduces a candidate moving mirror
\(\mathcal I(\theta)=R_\theta\mathcal I_0R_\theta^{-1}\), with
\(\mathcal I_0^2=I\), distinct from the fixed metric-sign operation. It does not
specify a full Kerr field map realizing that mirror.

In the positive orthonormal two-component coordinates of Chapter 11 receipt 190,
write

\[
B_g=\begin{pmatrix}0&-1\\-1&-1\end{pmatrix},\qquad
Z_g=\frac{2B_g+I}{\sqrt5},\qquad
J_2=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad X_g=J_2Z_g.
\]

Here \(Z_g,X_g\) are symmetric involutions and anticommute. In contrast,
\(J_2^2=-I\): the quarter-turn used to compare frames is **not** the involution.
As a reference representation for a noncentral internal mirror, take

\[
M(\theta)=R_\theta Z_gR_\theta^T,
\qquad X(\theta)=R_\theta X_gR_\theta^T.
\]

Using the same reference matrix does not identify this proposed moving mirror
with the thesis's fixed metric-sign operator. That physical identification has
not been made. Any real orthogonal two-dimensional involution with one positive
and one negative eigenline has such a reflection representation in an appropriate
orthonormal basis. If the physical Kerr operation is not of this type, the
candidate representation must change.

For the specified representation,

\[
M(\theta)^2=I,\quad M(\theta)^TM(\theta)=I,\quad
\operatorname{tr}M(\theta)=0,\quad\det M(\theta)=-1.
\]

It maps an internal circle to itself, applying twice restores the state, and no
third internal coordinate is required. The matrix acts on the internal field,
not on the triangular frame or its vertices. An isometric association of these
positive internal coordinates with the drawn plane is model data, not an
established isometry from the full Myers–Perry metric.

There is a decisive negative control. The actual fixed sheet-parity involution
restricts to \(U|_{V_g}=-I\). Consequently
\(R_\theta(-I)R_\theta^T=-I\) at every phase. That central operation alone
cannot produce a changing in-plane mirror by conjugation. The letter's separate
moving-mirror proposal is therefore a used hypothesis, not merely another name
for the known sheet parity.

## 2. Checkerboard on triangular cells

Assign \(\epsilon_i=+1\) to one orientation of elementary triangles and \(-1\)
to the other. Edge-neighbour triangles always have opposite signs. Their centres
form the degree-three honeycomb graph; six cells surround each original lattice
vertex. This is different from placing binary variables on the degree-six
vertices of the triangular lattice. The latter's antialignment frustration does
not apply to the user's face-based cells.

The internal channel pair is taken to be

\[
O_{i,Z}=\epsilon_i M(\theta_i),\qquad
O_{i,X}=\epsilon_i X(\theta_i).
\]

Each signed channel remains an involution. At a common phase, neighbouring
channels are opposite. The signs label this candidate local frame/configuration;
they are not claims of negative physical energy or automatically the eigenvalue
labels of the global Brandt involution.

Also, \(-M(\theta)=M(\theta+\pi/2)\). If all phases are free, a sign label and
a phase shift can describe the same local matrix. A physical binary degree of
freedom requires an operational distinction or locking constraint; it is not
obtained just by counting the two symbols.

## 3. Use the existing pair action to test the energy

Receipt 190 expresses the pair field as \(\psi=\operatorname{vec}(T)\).
Its two residuals are channel-intertwining defects. For an orthogonal link
\(T_{ji}\), normalized by \(\|\operatorname{vec}(T_{ji})\|^2=2\), the action
\(\kappa\langle\psi,H_{\rm sync}\psi\rangle/2\) becomes

\[
E_{ij}=\frac{\kappa}{8}\sum_{a=Z,X}
\|O_{j,a}T_{ji}-T_{ji}O_{i,a}\|_F^2.
\]

This normalization is checked against the Kronecker-matrix action, rather than
chosen after the desired energy is known.

Since \(J_2Z_gJ_2^T=-Z_g\) and \(J_2X_gJ_2^T=-X_g\), use \(T_{ji}=J_2\)
from the positive to the negative sublattice, and \(T_{ij}=J_2^{-1}=-J_2\)
in reverse. This is an internal frame transporter, not a prescription that the
black hole physically executes a quarter-turn. Direct substitution gives

\[
E_{ij}=2\kappa\sin^2(\theta_j-\theta_i).
\]

The checkerboard at common phase has zero *relative bond-defect* energy.
The zero of this term does not determine the absolute gravitating vacuum energy
or the mass of the constituent cells. A mismatched phase stores energy in the
bond term. If a single cell's two channel signs reverse with all phases and
links held fixed, each of its three bonds costs \(2\kappa\), hence
\(\Delta E=6\kappa\). A region reversed in that way costs \(2\kappa\) per
boundary link; bonds within the region stay satisfied.

The result depends on the transport prescription. Fixing \(T=I\) instead makes
aligned rather than opposite channel pairs have zero cost. Allowing links to
adjust freely as

\[
T_{ji}=R_{\theta_j}F_jF_i^TR_{\theta_i}^T,
\qquad F_i=I\text{ or }J_2,
\]

makes every phase configuration zero-defect. These links are pure frame changes:
their products telescope to identity around closed loops. All 36 elementary
hexagons of the periodic test pass that check. Thus a locking energy arises
only when the link variables or their dynamics are physically constrained.
The old pair action does not select the checkerboard and its links by itself.

This also explains why multiplying an aligned-frame transporter by \(-1\)
is insufficient to establish an energetic bit. Receipt 190 already allows
\(T=\pm I\) at zero cost, and their normalized pair projectors are identical.
Amplitude sign, local mirror sign and relative-frame transport must not be
silently identified.

## 4. Collective dynamics, under an explicit kinetic assumption

Near common phase, put \(\theta_i=\theta_0+\eta_i\). Then

\[
E=2\kappa\sum_{\langle ij\rangle}(\eta_i-\eta_j)^2+O(\eta^4),
\qquad K_\theta=4\kappa L_{\rm honeycomb}.
\]

The exact periodic graph has 72 cells and 108 links. Its Laplacian is an incidence
Gram matrix, has rank 71, annihilates the constant vector and has eigenvalue six
on the staggered sublattice vector. Thus for \(\kappa>0\) the phase Hessian has
71 positive directions and one uniform-phase zero direction. This is stability
of internal phase locking, **not** mechanical stability against bending, changing
cell sizes or moving the triangular boundaries.

To test evolution, one may additionally specify

\[
L_{\rm kin}=\frac{\rho}{16}\sum_i
\operatorname{tr}(\dot M_i^T\dot M_i)
=\frac\rho2\sum_i\dot\theta_i^2,\qquad \rho>0.
\]

The identity follows from \(\partial_\theta M=[J_2,M]\) and
\(\|\partial_\theta M\|_F^2=8\), checked exactly. The coefficient \(\rho\)
and the choice of evolution parameter are **additional physical assumptions**.
They are not obtained by imposing \(M^2=I\).

The resulting conditional equations are

\[
\rho\ddot\theta_i=-2\kappa\sum_{j\sim i}
\sin\bigl(2(\theta_i-\theta_j)\bigr),
\qquad
\rho\ddot\eta=-4\kappa L_{\rm honeycomb}\eta.
\]

A uniform \(\theta_i=\omega t+\theta_0\) solves these equations, keeps all
bond defects zero and carries kinetic energy \(72\rho\omega^2/2\) in the
periodic example. At every instant the internal maps still square to identity.
This gives a possible coherent evolution of involutions without moving the
triangular frames. The rate \(\omega\) is initial data in this model, not a
frequency selected by involution algebra. Relative-phase disturbances propagate
under the linearized equation; the uniform mode has frequency zero and the
staggered mode has \(\omega_{\rm stag}^2=24\kappa/\rho\).

No golden frequency ratio is forced by this *collective phase* model. That does
not mean the local Brandt spectrum has become nongolden: these are different
operators, with different physical roles and an unproved coupling between them.

## 5. Compatibility with the golden dynamics remains explicit

For a static \(B_g\), a generic moving \(M(\theta)\) does not commute with it:

\[
\|[B_g,M(\theta)]\|_F^2=10\sin^2(2\theta).
\]

Covariantly dressing \(B_g(\theta)=R_\theta B_gR_\theta^T\) restores
instantaneous commutation with \(M(\theta)\), but preserves
\(\chi_{B_g(\theta)}(\lambda)=\lambda^2+\lambda-1\). If this is a
time-dependent change of basis for an evolution equation, its connection term
must also be included; instantaneous commutation is not a complete dynamical
construction. The tests do not claim that the mirror creates its own time arrow
or replaces the physical Kerr/CT operation.

The useful positive result is therefore precise: **a checkerboard of internal,
in-plane involutions can be coupled through the existing finite pair-action
structure and have stable relative-phase modes, under specified links and a
positive kinetic term.** To make it the proposed collapse endpoint, derive the
mirror's action on the parent fields, the link constraints and coefficients,
and their coupling to the gravitational projection and lapse. That is narrower
than saying the picture is impossible, and narrower than saying gravity or a
resolved singularity has now been derived.

## Receipts and scope

[Sage source](203_inplane_involution_checkerboard.sage) ·
[machine receipt](_out/203_inplane_involution_checkerboard.json).
All **44 checks pass**, over exact rational functions or symbolic identities.
No chapter or correspondence edits were made for this experiment.

The actual pair-action source is Chapter 11 receipt 190, read in full; the
moving-mirror expression is from the current Turok letter's discussion following
the two involutions. PG-01 supplies the corrected triangular-face geometry.
Corpus searches covered SpherePacking, Mathlib and the three sibling namespaces;
the positivity argument uses the existing reduction in
`ClassicalRH/Confluence/GramWitness.lean`. These are Sage checks, not a new Lean
attestation or a derivation of the Kerr metric.
