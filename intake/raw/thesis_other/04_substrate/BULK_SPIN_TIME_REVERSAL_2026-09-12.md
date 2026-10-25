# Forward-time and reversed-time bulk spin

Tom Blackburn's clarification, 12 September 2026: include the backward-time
and forward-time bulk-spin branches in the Kerr and stability analysis.

**Result.** The pair (J,Ω)=(jn,ωn) and (−jn,−ωn), n=(1,1,1), has an exact
classical time-reversal relation. Horizon radii and the rotational grand-energy
term agree. Kerr radial and polar orbit equations also agree when the orbital
angular momentum is reversed with the hole. This establishes the paired
geometry and dynamics under reversal; it does not select a time arrow or
produce periodic reversal.

Reversing time does not turn a negative kinetic-energy direction into a positive
one. The existing linear Brandt superselection result is valid, but an exact
test below finds a coupling across its spectral split in the proposed interacting
finite perfect-square action. That interaction, or a constraint governing it,
is a concrete target for the proposed bulk mechanism.

**Verification:** [20 reversal checks](sage/bulk_spin_time_branches_2026_09_12.sage)
and [12 interaction checks](sage/perfect_square_krein_interaction_test_2026_09_12.sage),
all exact. These support the scoped proofs below, not a claim of a complete
physical reduction.

## 1. The two orientations of the same balanced bulk

The alignment field already used in [receipt 198](sage/198_golden_chiral_111_bulk_alignment.md) is

\[
P_\perp=I-\frac{nn^T}{3},\qquad
V_\perp(J)=\frac\kappa2J^TP_\perp J
          =\frac\kappa6\sum_{i<j}(J_i-J_j)^2.
\]

Its zero set is the whole line J=jn. In particular, both j>0 and j<0 have
zero alignment energy. For matched rotation rates,

\[
(J,\Omega)=(jn,\omega n)\quad\longleftrightarrow\quad(-jn,-\omega n),
\qquad -\Omega\cdot J=-3\omega j
\]

on either branch. These are parallel spin/rate branches with opposite global
orientations. An antiparallel choice J=jn, Ω=−ωn is a different pairing and
changes the rotational term's sign.

For a spin history, time reversal acts as
Jᴛ(t)=−J(−t), Ωᴛ(t)=−Ω(−t). At equilibrium this reduces to the displayed sign
pair. Calling the two histories “forward time” and “backward time” is a possible
orientation convention. The equations do not declare which branch is the
absolute future or prove that both histories coexist as physical components.

Three spin planes allow 2³ choices of individual orientation signs at fixed
magnitudes. A single global time reversal reverses all three together. These
are not three independent time dimensions.

## 2. The eight-dimensional metric obeys the reversal exactly

In a convention with rotational one-form dt−Σaᵢμᵢ²dφᵢ, write the rotating
part of the Myers–Perry metric as

\[
-dt^2+\sum_i(r^2+a_i^2)\mu_i^2d\phi_i^2
 +H\left(dt-\sum_i a_i\mu_i^2d\phi_i\right)^2.
\]

The remaining terms and H depend on the aᵢ through their squares. Pulling
back by t↦−t gives the metric with all aᵢ↦−aᵢ. Reflecting all azimuths has
the same effect. Reversing both t and all azimuths leaves the original metric
unchanged. This follows by direct substitution, and the receipt checks the
entire time/azimuth block symbolically.

The even-dimensional horizon equation and the rotation parameters give, in 8D,

\[
\Delta_8=\prod_{i=1}^3(r^2+a_i^2)-\mu r,\qquad
\Omega_{H,i}=\frac{a_i}{r_H^2+a_i^2},\qquad
J_i=\frac{M a_i}{3}.
\]

Thus Δ₈ and the mass parameter are unchanged, while ΩH,ᵢ and Jᵢ reverse
together. The horizon area and extremality condition are unchanged as well.
The conventional azimuthal sign can be reversed relative to
[Myers's review](https://arxiv.org/abs/1111.1903); the simultaneous-reversal
conclusion is independent of that choice.

For equal spins, the two extremal branches have the same r₀=|a|/√5.
They are two orientations of an extremal solution, not a time-dependent
calculation of a hole flipping between them. Time reversal also interchanges
future and past boundary conditions; imposing only a regular future horizon
already distinguishes the boundary-value problems.

## 3. What happens to the Queen's Kerr orbits

For four-dimensional Kerr, write the separated geodesic potentials as

\[
\mathcal R(r)=[E(r^2+a^2)-aL_z]^2
 -\Delta[m_p^2r^2+(L_z-aE)^2+Q],
\]

\[
\Theta(\theta)=Q-\cos^2\theta
 \left[a^2(m_p^2-E^2)+\frac{L_z^2}{\sin^2\theta}\right].
\]

Here Q is the Carter constant, not electric charge, and mₚ is the particle's
rest mass (zero for null geodesics). Direct algebra proves

\[
\boxed{\mathcal R(r;-a,-L_z)=\mathcal R(r;a,L_z),\qquad
\Theta(\theta;-a,-L_z)=\Theta(\theta;a,L_z).}
\]

So the reversed hole with the reversed orbital angular momentum has the same
radial turning points, circular-orbit conditions and polar turning points.
The orientation of the motion reverses. Reversing only a while holding Lz
fixed instead changes the relative prograde/retrograde configuration and
generally changes the radial potential.

This supplies an exact relation between the two 4D Kerr orientation branches.
It does not prove that the ES image of the 8D cell is that Kerr metric; the
dimensional-reduction conditions in the preceding notes still apply.

## 4. Bulk reversal is not yet an oscillation law

The existing alignment potential has no force along n:
n·∇V⊥=0. If one supplies the simple kinetic energy I|J̇|²/2, the equation is

\[
I\ddot J+\kappa P_\perp J=0.
\]

On J=j(t)n it reduces to j̈=0. It therefore does not generate periodic
forward/backward reversal. A restoring interaction along the balanced line,
an internal phase dynamics, or an explicitly defined exchange with the bulk
would be required to produce such motion. Their coefficients cannot be read
off from V⊥ alone.

Likewise, an internal half-cycle q↦−q is distinct from time reversal:
(−q)×(−q̇)=q×q̇, whereas time reversal changes the circulation's sign.
The earlier in-plane involution and the present reversed-spin pair must not
be identified solely because each has two labels.

## 5. Why a reversed-time branch does not repair the scalar kinetic sign

For an ordinary real scalar, time reversal means σᴛ(t,x)=σ(−t,x); it does not
universally mean σ↦−σ. First time derivatives reverse sign, but their quadratic
kinetic terms do not. The same holds for the cross term −∂f·∂σ when both
fields are reversed.

The auxiliary kinetic matrix found in the
[perfect-square exterior proof](PERFECT_SQUARE_KERR_EXTERIOR_2026-09-12.md) is

\[
K=\begin{pmatrix}-2\lambda f&1\\1&0\end{pmatrix},\qquad\det K=-1.
\]

For any real invertible field change S,

\[
\det(S^TKS)=-(\det S)^2<0.
\]

It still has opposite-sign eigenvalues. Two independent identical branches
have kinetic form K⊕K and two negative directions. Identifying the second
history as the first time-reversed history in a sum of the two actions doubles
the same kinetic form; it does not cancel it. These tests concern those specified
two-branch constructions, not every possible constrained theory.

Even the elementary trial σ±=σ₀±qt illustrates the distinction. On stationary
Kerr, □t=0 in Boyer–Lindquist coordinates, but
X±=λq²gᵗᵗ. The two signs give the same X, not opposite cancelling sources.
This trial also has horizon-regularity problems; it is only a diagnostic.

## 6. The existing ghost-decoupling result, and the new interaction test

Chapter 11 §11.2.6 and
[receipt 23](../11_qm_brandt_arithmetic/sage/23_ghost_decoupling_superselection.sage),
read in full, already address the spectral split. In the orthonormal Brandt
representation S, define Jᴷ=sign(S). The specified linear evolution
U(t)=exp(−iSt) commutes exactly with Jᴷ because both are functions of S.
Consequently the positive and negative spectral sectors do not mix under that
evolution. Reversing t preserves this result. This is a valid linear theorem.

The following question is different: does receipt 194's interacting real
finite action Sᴮ(s) preserve the same spectral subspace? This can be tested
without numerical diagonalization of all fifteen modes.

In the actual Brandt ordering let

\[
V=[e_4-e_6\mid e_7-e_8],\qquad
B V=V\begin{pmatrix}0&-1\\-1&-1\end{pmatrix},
\]

where indices start at zero. Set

\[
p=V\binom{1}{-\varphi^{-1}},\qquad
m=V\binom{1}{\varphi}.
\]

The receipt verifies Bp=φ⁻¹p and Bm=−φm, with pᵀGm=0 and
mᵀGm=5+√5. Thus p belongs to the positive Brandt spectral subspace and m to
the negative one. For s=εp+ξm, where ξ is a variation parameter, compute the exact action with all fifteen
components retained:

\[
S_B(s)=\tfrac12\|Hs-\lambda\Gamma_H(s,s)\|_G^2.
\]

Direct expansion over Q(√5) gives

\[
\boxed{\left.\frac{\partial S_B(\epsilon p+\xi m)}{\partial \xi}\right|_{\xi=0}
       =\frac{25\sqrt5-53}{2}\lambda^2\epsilon^3.}
\]

The coefficient is nonzero. Dividing by mᵀGm, the G-gradient's component
along m has coefficient
(89√5−195)λ²ε³/20. Hence, for λε≠0, the force from this action is not tangent
to the positive spectral subspace, even when initialized in the positive golden
direction. The free λ=0 action has zero such coupling, in agreement with the
linear result. Changing the sign of λ does not remove this λ² term.

**Scope.** This proves an interaction coefficient and failure of subspace
invariance for the specified G-gradient force (or an unconstrained dynamics
using that force). It does not invalidate receipt 23's linear evolution. Nor
does it identify this finite Krein-negative mode with the independent continuum
scalar's negative kinetic direction. That correspondence remains a physical
dictionary to establish. The result shows precisely why the linear theorem
cannot, on its own, establish decoupling for this interacting candidate.

## 7. Consequence for the proposed bulk mechanism

The backward/forward bulk-spin pair is mathematically consistent and has
matched Kerr geometry. If it is also intended to protect a physical sector,
its action must supply an invariant constraint or interaction rule that
handles the explicit coupling above. A symmetry of the stationary rotation
term alone does not do this.

The finite uniform-ground-state theorem and the conditional stationary Kerr
exterior theorem remain valid. They are equilibrium results. The physical
forward/backward-time interpretation, periodic bulk dynamics, and interacting
sector protection are additional statements requiring their own construction.

## Verification

The [reversal JSON](sage/_out/bulk_spin_time_branches_2026_09_12.json) records
20 checks and its source hash. The
[interaction JSON](sage/_out/perfect_square_krein_interaction_test_2026_09_12.json)
records 12 checks, exact mode vectors, the nonzero coefficient, and hashes of
its source and the inspected linear receipt. No chapter text was changed.

This extends the already read receipt 198 and the source-free action test;
it does not replace them. The corpus search included determinant/congruence,
involution, Dirichlet and kernel terms across the required vendored and sibling
trees. The determinant argument composes det(AB)=det A det B and det(Sᵀ)=det S
from Mathlib's matrix determinant infrastructure; the weighted graph identities
use the reductions described in the preceding proof note.
