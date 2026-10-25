# Full H4 window symmetry, a metric Maxwell response, and seventeen spinor channels

Tom Blackburn's construction; continuation calculation, 2026-10-04.

Tier: computation-grade for the exact finite group, tensor and character
calculations; a conditional variational argument for invariant boundary
responses; identification-grade for the proposed level-197 carrier map.

The existing two-shell Elser-Sloane projection has a stronger symmetry
than the sixty spatial rotations previously used in the continuum
comparison. An explicit folded pair of E8-root reflections preserves
the same lattice, parallel/perpendicular split and Voronoi-projection
window, while mixing the displayed fourth coordinate with space.
Together the generators give all 14,400 elements of H4.

This fixes the shape of invariant **four-dimensional** scalar and
Maxwell quadratic tensors, including variationally relaxed ones. An
actual 121-site accepted root-neighbor star realizes the metric Maxwell
tensor with its free-link corrector included. Its fundamental
binary-icosahedral spinor sector has seventeen mode channels. The
calculations are exact. The group order, invariant metric dimensions,
star flux tensor, free-link corrector and character multiplicities have
an independent replay in FLINT rational arithmetic. The Clifford-grade
intertwiners, spin lift and homogeneous coframe control are checked in
the Sage producer.

## Use the projection and window already in the thesis

The input is the R_parallel/R_perp two-shell projection of
[receipt 196](../sage/196_elser_sloane_projected_moment_bridge.sage),
with R R-transpose=(5+sqrt(5)) I4, P P-transpose=(5-sqrt(5)) I4 and
R P-transpose=0. This is the same projection used by the
[Voronoi-window certificate](../review_checks_2026-10-02/elser_voronoi_window_certificate_audit.md).
The distinct five-shell [I|phi I] projection is not identified with it.

The previous [spatial symmetry calculation](../review_checks_2026-10-02/elser_voronoi_spatial_symmetry_audit.md)
gave two E8 automorphisms whose physical actions fix the fourth row and
generate 60 rotations. Their scalar tensor constraint allowed
diag(c_s,c_s,c_s,c_t). That was the constraint from that subgroup.

Put phi=(1+sqrt(5))/2 and take the two orthogonal E8 roots

\[
r=(1,0,0,0,0,0,0,1),\qquad
s=\tfrac12(1,1,1,1,1,-1,1,-1).
\]

Their physical projections satisfy R s=phi R r. Since each root has
squared norm two, the folded ambient involution is

\[
\mathcal I=(I-rr^T)(I-ss^T)=I-rr^T-ss^T.
\]

It permutes the full E8 root set and preserves both four-planes. Its
physical action is the reflection

\[
O=I-\tfrac12 nn^T,\qquad n=Rr=(1,\varphi,0,1/\varphi),\quad n^Tn=4.
\]

The perpendicular action is its golden conjugate. Hence R I=O R and
P I=O_perp P exactly. The ambient determinant is +1 and both four-plane
determinants are -1. This reflection mixes the fourth coordinate with
the first two. The two old rotations and this folded reflection generate
a faithful permutation group of order 14,400 on the E8 roots.

Because an E8 root-set isometry preserves the E8 lattice and its Voronoi
cell, it preserves the specified projected window. This gives an actual
symmetry of the full accepted unit-root graph. It is not a choice of
orientation-averaging weights.

## The metric constraint survives the corrector

For the four-dimensional vector representation, the exact symmetric-form
invariance equations have rank nine in ten unknowns. Their solution is
c I4. For the exterior-square representation on two-forms, the equations
have rank twenty in twenty-one unknowns. Their solution is lambda I6.

The same result applies after relaxation. Consider a centered finite
region whose graph, weights, boundary and free variables are invariant
under these three generators. Transforming a trial field and its
boundary data gives another trial field with the same energy. Minimizing
therefore preserves the symmetry of the quadratic boundary-response
tensor. The effective scalar tensor is c I4; the effective Maxwell
two-form tensor is lambda I6.

This strengthens the older c_s/c_t conclusion for that **full-root,
H4-invariant action and boundary prescription**. The earlier local drift,
anisotropic off-center moments and positive-density corrector energy
reduction remain valid. They can change the coefficient without creating
an independent fourth-axis coefficient in an invariant variational
response. Existence of an infinite-volume homogenized operator is still
a separate statement.

## A concrete accepted star passes the Maxwell closure test

Take the origin and its 120 accepted root neighbors in the same window.
They are the outer physical H4 shell. Include every E8-root edge between
these vertices and every triangle of that induced graph. The counts are

\[
|V|=121,\qquad |E|=2040,\qquad |F|=12720.
\]

The origin has degree 120 and the other vertices have degree 33.
The acceptance certificate is particularly short: for an outer root v,
the perpendicular projection of v is a feasible Voronoi witness whose
largest root pairing is 2/sqrt(5)<1. The excluded inner roots have
two-facet dual certificates with positive gap
(1-1/sqrt(5))/2. These agree with the earlier origin-neighbor certificate.

For a constant two-form, put its link potential at
b_ij=(x_i wedge x_j)/2. Each oriented triangular flux is the corresponding
area bivector. Give the triangles the same unit-face energy convention
used in the existing photon construction.

Fix the outer edges as boundary data and vary all 120 radial edges.
The exact affine-flux gradient with respect to those free links is zero.
Their Hessian is the outer adjacency graph's Laplacian, of rank 119;
the remaining direction is the common gauge shift. Thus the affine
flux minimizes the whole free-link quadratic problem.

In the ordered two-form basis (01,02,03,12,13,23), the resulting tensor is

\[
\boxed{H_{\rm eff}=(12000+4440\sqrt5)I_6.}
\]

If physical coordinates are normalized by R/sqrt(5+sqrt(5)), the same
tensor is (345+33sqrt(5)) I6. With the wedge-pairing matrix P_wedge,
(P_wedge H_eff)^2=lambda squared I6 exactly. This is a metric Maxwell
response of an actual accepted finite graph, with its free-link
corrector checked. No mixed-face coefficients were adjusted to obtain it.

The central Dirac-stencil second moment is also scalar:
sum_neighbors x x-transpose=(180+60sqrt(5)) I4 in the displayed coordinates.
The selected fourteen-site D4/FCC comparison action has its own broken
symmetries and coefficients; applying this result to its physical loop
limit requires an invariant completion or a controlled limiting map.

## Dirac covariance and the common coframe

The intertwiner dimensions from a vector momentum to Clifford grades
zero through four are

\[
(0,1,0,0,0).
\]

Thus an H4-covariant, reflection-even first-order Dirac symbol has the
usual gamma-dot-momentum form up to its scalar normalization. The
scalar and Maxwell quadratic tensors have the same Euclidean metric
shape. The existing algebraic Wick map diag(1,1,1,i) consequently gives
the same Lorentzian bilinear metric in both symbols.

The folded involution has an explicit spin lift
U=gamma5 gamma(n/2). It obeys U squared=-I4 and implements O on the
gamma matrices by conjugation. This is the order-four spin lift of the
geometric involution. It does not fix the physical clock rate or identify
this spin transformation with the electromagnetic phase representation.

There is also a common homogeneous-coframe law. Deform the embedded
cell by an orientation-preserving matrix F, keep the material spin frame,
and divide its energy by the transformed volume. Then

\[
g=(FF^T)^{-1},\qquad
H_F=\frac{\lambda}{\det F}\,\wedge^2(FF^T)
=\lambda\sqrt{\det g}\,\wedge^2g^{-1}.
\]

The Dirac symbol uses gamma_F^mu=sum_a F_(mu,a) gamma^a and has the
same inverse metric FF-transpose. For a symmetric metric tangent h,
F=I-h/2 at first order gives

\[
\delta\gamma^\mu=-\tfrac12h^\mu{}_{\nu}\gamma^\nu,\qquad
\delta H/\lambda=\tfrac12\operatorname{tr}(h)I_6-h^{[2]}.
\]

Here h^[2] acts on both bivector slots. In the static convention of the
existing [Ricci/golden metric completion](../../10_sm_lagrangian/review_checks_2026-10-03/e167_e197_static_metric_tangent_completion_audit.md),
h_spatial=G_X-tr(G_X) I3 and h_i3=h_33=0 give diag(G_X,-G_X), together
with the corresponding electron coframe vertex. This supplies a common
principal-symbol coupling for that specified metric comparison.
Inhomogeneous spin connections, the selected Ricci/source dynamics and
the full interacting lattice/continuum limit still require construction.

## Seventeen geometric spinor channels

The normalized inner H4 shell is a 120-element unit-quaternion group,
verified by exact multiplication. Conjugation gives the binary
icosahedral spin cover of the sixty spatial rotations. On the accepted
star, its site character is 1 plus the number of fixed outer vertices.
If chi_2(q)=2 Re(q) is the fundamental spinor character, its multiplicity
in site functions tensored with a Weyl doublet is

\[
\boxed{m_2=\frac1{120}\sum_{q\in2I}
(1+\#\operatorname{Fix}_{120}(q))\,|\chi_2(q)|^2=17.}
\]

There is an explicit basis. The quaternion real coordinate has nine
levels. Scalar functions on those levels, together with the origin,
give ten channels. Seven noncentral levels also have the radial Pauli
function i sigma-dot-u, giving seven further doublet channels. Their
Gram matrix is positive and block diagonal: scalar norms are the orbit
sizes, and vector norms are orbit_size times (1-t squared).

Thus the Weyl isotypic space has dimension 34 and the Dirac one dimension
68, with a seventeen-dimensional multiplicity space. These are geometric
mode channels of one spinor field. They provide a candidate carrier of
the same dimension as the thesis's level-197 Brandt space and degree-17
determinant. The degree-18 electron source equation is already stated in
Chapter 7. The present calculation has not identified the geometric
operator with B2(197), selected its charged eigenline, or derived the
magnetic source/coefficient from the dimension match.

## The operator and source continuation

The [next calculation](../../09_strong_yangmills_qed_precision/review_checks_2026-10-03/c4_c7_regulated/COFRAME_SOURCE_LOOPS_AND_RESONANCE_REDUCTION.md)
has now constructed the actual degree-aware Wilson kernel on this star
and all six magnetic-plane vertices on the channel basis. Its free Dirac
carrier is invariant and has a 34-by-34 multiplicity matrix. At m=2, r=3,
the chiral 17-by-17 Schur matrix has minimal polynomial degree 15;
the actual level-197 Brandt matrix has degree 17. Thus this particular
fixed-mass reduction is not related to B2(197) by similarity and a
nonzero affine rescaling. This does not rule out a different dynamical,
energy-dependent reduction.

Each magnetic Pauli component has a rank-16 commutator with the free
Schur matrix. The folded involution transforms the selected spatial
carrier to another free invariant carrier, and the magnetic/coframe
sources couple to modes outside it. The full 484-component mixed
response is now evaluated with those modes eliminated by a Schur
complement, retaining their induced source terms. The exact matrices
and numerical response are in `h4_spinor_current_reduction.json` and
`h4_eliminated_source_response.json`. The same homogeneous coframe law
also supplies direct electron vertices for the saved fourteen-site
noncrossing diagram family through twelve loops; it does not replace
that action or establish a full physical anomaly.

## Verification and next physical use

The [Sage producer](h4_window_metric_and_spinor.py) and
[exact receipt](h4_window_metric_and_spinor.json) give all generators,
projection identities, field encodings, scalar/two-form invariant ranks,
star data and spinor characters. The [independent checker](check_h4_window_metric.py)
generates E8 roots directly and uses FLINT rational blocks for Q(sqrt(5)).
It independently verifies the group order, invariant dimensions, all
12,720 flux contributions, zero corrector gradient, Hessian rank and
seventeen-channel count. Its [receipt](check_h4_window_metric.json) passes.

This gives a more constrained geometry-to-field comparison before the
physical C5 extraction: a common quadratic metric form and a concrete
spinor carrier. It neither replaces the completed finite C5 matrices nor
establishes a positive Lorentzian state, a homogenized interacting theory,
the Brandt operator identification, or the scalar C5 value. The next
operator/source matching must use these exact carriers and the existing
thesis equations, with those distinctions retained.

```sh
H4_CHECKS=thesis_final/04_substrate/review_checks_2026-10-04
/opt/homebrew/Caskroom/miniconda/base/bin/sage -python "$H4_CHECKS/h4_window_metric_and_spinor.py"
research_tools/python/bin/python "$H4_CHECKS/check_h4_window_metric.py"
```
