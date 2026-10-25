# PG-01 — What if gravity deforms the projection and changes the clock?

Exploratory calculation, 2026-09-09. This tests Tom Blackburn's question; it is not
an adopted thesis conclusion. No chapter or correspondence text is changed by
this experiment.

**Subsequent clarification:** the black hole is represented by an internal circle
inside each fixed triangular cell; the circle's configuration involutes, not the
tile. The clarified checkerboard and its phase-dressed mirror are tested in
[IC-01](203_inplane_involution_checkerboard.md). The vertex-pixel frustration and
rigid half-turn below are diagnostic alternatives, not that clarified proposal.

## Result first

There are three distinct results.

1. The existing spatial deformation gives the triangular sheet but leaves the
   actual selected golden carrier unchanged. Distorting output coordinates or
   uniformly slowing a clock does not change its dimensionless spectrum.
2. A shared spatial/clock **frame deformation** can produce a genuinely curved
   metric and a decreasing clock rate. A worked example satisfies Einstein's
   equations with a specified canonical scalar and negative cosmological
   constant. These are control-model assumptions, not a derivation from the
   eight-dimensional parent or the thesis's perfect-square action.
3. Changing the conductance of the **existing compression-labelled edge** does
   change the golden block. The exact interpolation passes through a nongolden
   pair and ends at a sign-reflected golden pair. It preserves the Ward photon,
   self-adjointness and mirror parity. Relating that conductance to the spatial
   deformation is still a constitutive assumption.

Thus the question has a constructive partial answer: changing effective geometry
and transport can alter clock rates and the spectral block without asserting
literal compression of the parent black holes. A passive projection alone does
not establish that mechanism, and this test does not derive an extremal horizon.

**Status:** computation-grade for the exact matrices and symbolic metric tests;
identification-grade for their proposed common gravitational interpretation.

## 1. Starting from the actual thesis maps

The script reconstructs the precise two-shell map \(R_\parallel\) and its
complement from Chapter 4 receipt 196, rather than replacing them with the
distinct five-shell map. It verifies

\[
R_\parallel R_\parallel^T=cI_4,\qquad c=5+\sqrt5,
\qquad P_\parallel=R_\parallel^TR_\parallel/c.
\]

With the selected \([111]\) normal, write

\[
F_s=Q+sP_n,\qquad A_{s,N}=\operatorname{diag}(F_s,N),
\qquad R_{s,N}=A_{s,N}R_\parallel.
\]

Here \(s\) is a spatial deformation parameter and \(N\) is a candidate clock-rate
factor. Equating them is an additional hypothesis. The exact output Gram is

\[
R_{s,N}R_{s,N}^T=c\operatorname{diag}(Q+s^2P_n,N^2),
\qquad \det(R_{s,N}R_{s,N}^T)=c^4s^2N^2.
\]

At \(s=0,N=1\), the map has rank three: two spatial directions and the selected
fourth coordinate survive. At \(s=N=0\), its rank is two. Calling that fourth
coordinate physical time remains the split used conditionally in receipt 196.
A vanishing coordinate clock factor is not by itself proof that proper time ceases.

For nonzero \(s,N\), the normalized parent projector is unchanged:

\[
R_{s,N}^T(R_{s,N}R_{s,N}^T)^{-1}R_{s,N}=P_\parallel.
\]

This family changes the output scale, not the four-plane selected inside the
parent. Moreover, the actual selected clock coefficients from receipt 198,
\(u=(1,-1,0)^T\) and \(v=(0,1,-1)^T\), satisfy
\(F_su=u\), \(F_sv=v\), even at the sheet. The normal compression therefore
does not itself force that transverse sector to lose its golden structure.

SP-04 already supplies the FCC quotient and its six-triangle neighbourhoods.
PG-01 does not assume that the complete projected 240-root multiset is an FCC
lattice or that a geometric projection fixes an acceptance window or bond rule.

## 2. Coordinate distortion, clock slowing and an observation are different

The actual level-167 odd block is recomputed from the Brandt module:

\[
B_g=\begin{pmatrix}0&-1\\-1&-1\end{pmatrix},
\qquad \chi_g(\lambda)=\lambda^2+\lambda-1.
\]

An invertible change of coordinates gives \(MB_gM^{-1}\), with the same
characteristic polynomial. If an energy form is pulled back instead, both the
energy and the norm must transform:

\[
K'=M^TB_gM,\qquad G'=M^TM.
\]

The generalized eigenvalues of \((K',G')\) remain those of \(B_g\). Ordinary
eigenvalues of \(K'\) alone can spuriously suggest a changed clock.

A common lapse gives \(B_{g,N}=NB_g\), so

\[
\chi_{g,N}(\lambda)=\lambda^2+N\lambda-N^2.
\]

At nonzero \(N\), the rates rescale but their ratio does not. The same observation
applies to the physical candidate \(H_g=3I-B_g\) when the entire Hamiltonian is
multiplied by the lapse; \(B_g\) is not silently equated with the chiral rotation
generator, which receipt 198 explicitly distinguishes.

Discarding a component creates another possible false positive. In the golden
eigenbasis, rotate by 45 degrees and observe only the first component. The full
rotated block is

\[
\widetilde B_g=
\begin{pmatrix}-1/2&-\sqrt5/2\\-\sqrt5/2&-1/2\end{pmatrix}.
\]

The visible diagonal is the nongolden number \(-1/2\), but its coupling to the
hidden component has squared magnitude \(5/4\). Eliminating that component
exactly gives the observed resolvent

\[
\left[z+\frac12-\frac{5/4}{z+1/2}\right]^{-1}
=\frac{z+1/2}{z^2+z-1}.
\]

The poles remain golden. The apparent new one-component generator neglects
memory of the discarded component. A true autonomous quotient must have an
invariant kernel; a general rotated observation does not. This is not a no-go
against nonlinear projections, dynamical coupling or justified coarse-graining.

## 3. A source-connected interaction test does change the spectrum

The letter's §6 identifies the odd pair \((7,8)\), in its zero-based vertex
ordering, with the compression-labelled output. That identification is retained
as such, not promoted to a physical gravitational theorem.

Let \(G\) be the positive Brandt inner-product matrix,
\(H=3I-B_2\), \(b=e_7-e_8\), and
\(c_{78}=(GB_2)_{78}>0\). Reduce that edge's conductance by a factor
\(w\in[0,1]\):

\[
H_w=H-(1-w)c_{78}G^{-1}bb^T.
\]

The numerical source uses its symbolic variable `s` for \(w\), but the distinction
is important: **\(w=s\) is a candidate coupling law, not a derived identity**.
Reducing an edge conductance is not the same as compressing its spatial length.
Other constitutive laws can reverse the relation or change its rate.

For this whole family,

\[
H_w\mathbf1=0,\qquad GH_w=H_w^TG,\qquad [H_w,W]=0.
\]

The off-diagonal conductances stay nonnegative. The weighted Laplacian remains
positive semidefinite, including at the removed-edge endpoint: its quadratic
form is still a sum of nonnegative conductance-weighted squared differences.
The golden subspace is invariant, so this is an exact closed two-component
calculation, unlike the single-component observation above.

Writing the effective block as \(B_{g,w}=3I-H_w|_{V_g}\) gives

\[
B_{g,w}=\begin{pmatrix}0&-1\\-1&1-2w\end{pmatrix},
\qquad
\chi_{g,w}(\lambda)=\lambda^2+(2w-1)\lambda-1.
\]

| conductance factor | effective spectral pair |
|---|---|
| \(w=1\) | \(\{\varphi^{-1},-\varphi\}\) |
| \(w=1/2\) | \(\{1,-1\}\) |
| \(w=0\) | \(\{\varphi,-\varphi^{-1}\}\) |

Goldenness is lost at intermediate weights and recovered in a reflected form
at the endpoint. More precisely, with \(Z=\operatorname{diag}(1,-1)\),

\[
B_{g,1-w}=-ZB_{g,w}Z,\qquad \det B_{g,w}=-1.
\]

This is an exact parameter-reflection identity, **not yet physical time reversal**.
Nor does it restore the sheet's threefold symmetry on the clock field: the block
has two distinct real eigenvalues throughout. It does not satisfy SP-04's separate
symmetry-restoration hypothesis. What succeeds is a controlled change of the
projected/effective transport operator without losing the Ward photon or mirror
parity. What is unproved is its origin in a changing projection of intact parent
cells, or its agreement with the full Ricci-flow vector field.

## 4. A shared geometric and clock deformation can have real curvature

Use adapted coordinates \((t,x,y,z)\), with \(z\) the local packing-normal
direction and \(x,y\) tangent to the candidate sheet. Specify the coframe metric

\[
ds^2=-N(x)^2dt^2+dx^2+dy^2+s(x)^2dz^2.
\]

This is a **metric ansatz**. It is not yet derived from \(R_{s,N}\), the black-hole
parent or the finite transport action. Its scalar curvature is computed directly
from its Christoffel symbols and Riemann tensor:

\[
\mathcal R=-2\left(\frac{N''}{N}+\frac{s''}{s}
                         +\frac{N's'}{Ns}\right).
\]

The calculation follows the Levi-Civita curvature conventions reviewed in
[Carroll's curvature notes](https://preposterousuniverse.com/wp-content/uploads/grnotes-three.pdf).

Why a coframe rather than merely a coordinate map? An ordinary local coordinate
change \(Z=s(x)z\) has differential
\(dZ=s\,dz+zs'\,dx\). Its pullback of flat spacetime contains the cross terms:

\[
ds^2=-dt^2+dx^2+dy^2+(s\,dz+zs'\,dx)^2.
\]

All its Riemann components vanish where the coordinate change is invertible.
Dropping the cross terms defines a different metric; it is not an innocuous
rewriting of the same map. This control concerns a same-dimensional coordinate
change. It does not exclude curved induced geometry from a higher-dimensional
embedding or a nontrivial reduction of an already curved parent.

There is also a tensor-type distinction: the fixed-weight jump second moment
scales as \(s^2\) in its normal **principal-symbol** entry. The covariant metric
above scales as \(s^2\), but its inverse scales as \(s^{-2}\). Identifying the two
models requires a specification of coordinates, weights, measure and time
normalization. Their matching cannot be inferred from the shared matrix entries.

For the explicit shared choice \(N=s=e^{-kx}\), \(k>0\),

\[
ds^2=e^{-2kx}(-dt^2+dz^2)+dx^2+dy^2,
\qquad \mathcal R=-6k^2,
\qquad R_{abcd}R^{abcd}=12k^4.
\]

Both invariants stay finite while the normal length scale and coordinate clock
rate tend to zero as \(x\to+\infty\). Static clocks have
\(d\tau=e^{-kx}dt\). This is an asymptotic degeneration of the chosen frame,
not a rank-two spacetime at any finite \(x\): the constant-time proper distance
along \(x\) is infinite. No regular sheet horizon or global extension is established.

The mixed Einstein tensor is
\(G^\mu{}_{\nu}=k^2\operatorname{diag}(1,1,3,1)\).
It is not a pure cosmological-constant vacuum. As a consistency control, in units
\(8\pi G=1\), the canonical scalar
\(\chi=\sqrt2ky\) and \(\Lambda=-2k^2\) satisfy

\[
G_{\mu\nu}+\Lambda g_{\mu\nu}
=\partial_\mu\chi\partial_\nu\chi
-\frac12g_{\mu\nu}(\partial\chi)^2,
\qquad \Box\chi=0.
\]

This scalar and cosmological constant are supplied assumptions, not extracted
from the thesis's perfect-square field or its discrete Einstein weighting.
The example demonstrates consistency of a shared frame/clock deformation with
a specified gravitational model, not microscopic emergence of that model.

The endpoint cannot be chosen carelessly. With the same shared rule but a linear
finite-distance zero, \(N=s=x\) for \(x>0\), the scalar curvature is
\(-2/x^2\), which diverges. A vanishing projection determinant alone does not
establish a regular extremal boundary.

## 5. What this leaves to test next

The concrete next connection is a law relating the visible deformation to
the **physical edge conductances and clock lapse**, for example
\(w=w(s)\), \(N=N(s)\), derived from the existing action rather than chosen to
hit a desired spectrum. It must distinguish an internal Brandt operator from
an effective projected transport operator. Its geometry also needs the metric/
principal-symbol match above. The letter's tested quadratic load and edge
contraction are useful starting constraints, but do not specify that whole law.

This respects Chapter 11 receipts 181–182: a static golden-field-linear
Hecke-equivariant rank-eight or rank-four quotient of the undeformed finite
module is excluded. Changing effective transport is a different hypothesis;
it is not a retroactive construction of that excluded quotient.

## 6. The proposed endpoint: an involuting binary sheet

**Clarification from Tom:** the black holes are involuting *in the plane*.
Their centres remain in the locked sheet; the binary labels are not a demand
that neighbouring cells alternate signs. The antialignment calculation below
is only a conditional control, not the proposed local mechanism.

The minimal planar realization is an internal half-turn. For the already
selected tangent vectors \(u,v\), let
\(q=a u+b v\). The ambient extension
\(I_{\rm pl}=P_n-Q\) fixes the normal and satisfies

\[
I_{\rm pl}^2=I,\qquad I_{\rm pl}q=-q,
\qquad n\cdot q=0.
\]

At fixed site centre \(c_i\), this acts on the internal displacement
\(c_i+q\mapsto c_i-q\), not on the centre or the lattice spacing. A phase
parametrization \(q(\theta)=a_0(e_1\cos\theta+e_2\sin\theta)\) in an
orthonormal tangent basis gives \(q(\theta+\pi)=-q(\theta)\). It introduces
an internal phase, but no motion normal to the sheet. The phase rate and its
relation to proper time are additional dynamical data.

There is an important sign distinction:
\((-q)\times(-\dot q)=q\times\dot q\). Opposite half-cycle states have
the same circulation orientation. Time reversal instead sends
\(q\times\dot q\) to its negative. Thus the \(+1/-1\) labels can describe
opposite phases without being opposite arrows of time. This planar half-turn
is an exact kinematic control; identifying it with the black hole's physical
inside-out or CT operation still requires that operation on the cell fields.

Tom's further hypothesis is that the classical black-hole singularity marks the
breakdown of the smooth spacetime description, leaving small black-hole cells
locked into a sheet, with local orientation labels \(\sigma_i=\pm1\). This is a
proposed microscopic replacement for the classical singularity, not a consequence
of calling a rank-deficient projection singular.

There are two dimension counts to distinguish. If two spatial directions and an
ordinary clock survive, the effective description is \(2+1\)-dimensional. If the
continuum clock also degenerates, the limiting image in this test has only two
directions. A microscopic update or involution could still be postulated, but its
ordering parameter must not silently be identified with the lost proper-time
coordinate. The static exponential metric above is not a simulation of such a
phase transition; the finite-distance linear control instead has divergent
curvature. Neither result establishes the proposed regular microscopic endpoint.

For a two-state cell, exchange of the states is represented by

\[
X=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad X^2=I.
\]

The states labelled \(+1,-1\) are exchanged by \(X\); the eigenvectors of \(X\)
are their symmetric and antisymmetric combinations, with parity eigenvalues
\(+1,-1\). State labels and parity eigenvalues are therefore not the same
assignment. This local two-state ansatz is also not automatically fifteen
independent copies of the actual level-167 involution. Its black-hole interpretation,
physical pixel area, interaction and update rate need separate justification.

There is an immediate geometry test if opposite nearest-neighbour signs are
preferred. On every triangle,

\[
(\sigma_1\sigma_2)(\sigma_2\sigma_3)(\sigma_3\sigma_1)=1.
\]

All three bonds cannot have product \(-1\). For the specified antialigning
interaction \(E=J\sum_{\langle ij\rangle}\sigma_i\sigma_j\), \(J>0\), each
triangle has minimum energy \(-J\), with one same-sign bond. On the periodic
triangular sheet every edge belongs to two triangles, giving a lower bound of
one-third same-sign bonds. The explicit stripe assignment
\(\sigma_{m,j}=(-1)^m\) attains it on the \(6\times6\) mesh: 36 of its 108
bonds are same-sign, and all 72 triangles attain their individual minima.

An isolated hexagonal ring *can* alternate: there are exactly two alternating
sign assignments. Filling it with triangles is what introduces the obstruction.
Thus binary pixels do not invalidate the triangular sheet, but a demand for
perfect nearest-neighbour alternation would. Ferromagnetic synchronization,
frustrated antialignment, multi-component states and a different graph are
different candidate locking laws; this experiment does not select one.

The simultaneous involution \(\sigma_i\mapsto-\sigma_i\) preserves every bond
product and hence this interaction energy. That supplies a kinematically
consistent globally flipping binary pattern, not an equation that makes it flip.
Also, a local internal bit can transform trivially under spatial rotations;
SP-04's obstruction for the *geometric transverse two-component representation*
does not automatically apply to this different carrier.

The proposed chain is now explicit:
gravitational frame/transport change, clock dilation, failure of the smooth
description, then a binary involuting sheet. The tests establish useful pieces
and constraints on that chain. They do not yet join it into an on-shell
black-hole collapse solution or derive the endpoint interaction from the
eight-dimensional Myers–Perry cells.

## Verification and provenance

[Source](202_projection_gravity_clock_test.sage) and
[machine-readable receipt](_out/202_projection_gravity_clock_test.json).
The receipt records the exact input-source hashes and the check count. The
initial symbolic run exposed a Sage/SymPy coercion issue; the corrected run
keeps the curvature comparisons in SymPy's expression domain.

Primary local inputs, read in full: Chapter 4 receipts 196, 198 and 201;
Chapter 11 receipts 181 and 182. The directly relevant gravity/load sections
of the current Turok letter were also checked; the correspondence is untouched.

Corpus search covered `SpherePacking`, Mathlib and the sibling `ClassicalRH`,
`RiemannHypothesis`, and `PrimeNumberTheoremAnd` trees, using Gram, invariant
subspace, orthogonal projection, positive semidefinite and characteristic
polynomial/conjugation terms. The reusable reductions are
`ClassicalRH/Confluence/GramWitness.lean` (factored positivity),
`Mathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean`
(`charpoly_units_conj`, similarity invariance), and the packing corpus's
`Lemma19/ContainsD3.lean` for the lattice context used in SP-04. No new Lean
proof or formal certification of the gravitational model is claimed.
